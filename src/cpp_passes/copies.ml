(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Copies of a local, propagated.  See [copies.mli]. *)

open Names

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type decl = Cpp_ir.Lowered.Decl.t
type phase = Cpp_ir.Lowered.phase

module Map = Cpp_ir.Map
open Local_facts

(* Copies propagated: see [copies.mli]. *)
let decl (d : decl) : decl =
  let body params (ss : stmt list) =
    let decls = Hashtbl.create 16 in
    let declare x (t : ty) =
      Hashtbl.replace decls x (match Hashtbl.find_opt decls x with Some _ -> false | None -> Plain_moves.bit_copied t)
    in
    List.iter (fun (x, t) -> declare x t) params;
    let rec note (s : stmt) =
      ( match s with
      | Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), _) | Declare (x, t, _) | Declare_value_initialized (x, t) ->
        declare x t
      | s -> List.iter (fun x -> Hashtbl.replace decls x false) (bound_otherwise s) );
      Cpp_ir.Children.stmt nv s
    and nv : phase Cpp_ir.Children.visitor =
      {expr = (fun e -> ne e); stmt = note; type_ = ignore}
    and ne (e : expr) =
      (match e with Lambda l -> List.iter (fun (t, x) -> Option.iter (fun x -> declare x t) x) l.params | _ -> ());
      Cpp_ir.Children.expr nv e
    in
    List.iter note ss;
    let plain x = Hashtbl.find_opt decls x = Some true in
    (* Whether [ss] may write [x] other than by assigning it: by its address,
       or as a mutable reference argument. *)
    let escapes x (ss : stmt list) =
      let found = ref false in
      let is_x (e : expr) = match e with Local y -> Id.equal x y | _ -> false in
      let rec v : phase Cpp_ir.Children.visitor = {expr = (fun e -> fe e); stmt = (fun s -> Cpp_ir.Children.stmt v s); type_ = ignore}
      and fe (e : expr) =
        ( match e with
        | Unary (Address_of, a) when is_x a -> found := true
        | Foreign (_, f) ->
          let values = Array.of_list f.values in
          let rec scan = function
            | Cpp_ir.Foreign.Text t :: Value i :: _
              when i < Array.length values && is_x values.(i)
                   && String.length (String.trim t) > 0
                   && (let t = String.trim t in t.[String.length t - 1] = '&') ->
              found := true
            | _ :: rest -> scan rest
            | [] -> ()
          in
          scan f.pieces
        | Call ({params = Types ts; _}, _, args) when List.length ts = List.length args ->
          List.iter2 (fun (t : ty) a -> match t with Reference (Lvalue, t') when (match t' with Const _ -> false | _ -> true) && is_x a -> found := true | _ -> ()) ts args
        | _ -> () );
        Cpp_ir.Children.expr v e
      in
      List.iter (Cpp_ir.Children.stmt v) ss;
      !found
    in
    let rename x y (ss : stmt list) =
      let rec fe (e : expr) : expr = match e with Local z when Id.equal z x -> Local y | _ -> Map.expr (m ()) e
      and fs (s : stmt) : stmt = Map.stmt (m ()) s
      and m () = Map.make ~expr:fe ~stmt:fs ~type_:Fun.id () in
      List.map fs ss
    in
    (* [rest], after the copy [x] of [y], reading [y] for [x], where that
       reads the same value. *)
    let propagated x y (rest : stmt list) =
      let declared = Cpp_ir.Variables.declared rest in
      if Id.Set.mem x (assigned_in rest)
         || Cpp_ir.Variables.mem x declared || Cpp_ir.Variables.mem y declared
         || escapes x rest || escapes y rest
      then None
      else
        let rec split before = function
          | [] -> Some (List.rev before, [])
          | s :: after when Id.Set.mem y (assigned_in [s]) -> (
            match store s with
            | Some (z, _) when Id.equal z y && not (Cpp_ir.Variables.Uses.(is_read x (of_body after))) && not (Cpp_ir.Variables.read_in_lambda x (List.rev before)) ->
              Some (List.rev (s :: before), after)
            | _ -> None )
          | s :: after -> split (s :: before) after
        in
        match split [] rest with
        | Some (upto, after) -> Some (rename x y upto @ after)
        | None -> None
    in
    let rec stmts (ss : stmt list) : stmt list =
      match ss with
      | (Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), Local y) as s) :: rest
        when (not (Id.equal x y)) && plain x && plain y && Plain_moves.bit_copied t -> (
        match propagated x y rest with
        | Some rest -> stmts rest
        | None -> Map.stmt (rw ()) s :: stmts rest )
      (* What a propagation leaves of a copy put back, [x = x;], does
         nothing. *)
      | s :: rest when (match store s with Some (x, Local y) -> Id.equal x y | _ -> false) -> stmts rest
      | s :: rest -> Map.stmt (rw ()) s :: stmts rest
      | [] -> []
    and rw () = Map.make ~stmts ~expr:(fun e -> Map.expr (rw ()) e) ~stmt:(fun s -> Map.stmt (rw ()) s) ~type_:Fun.id () in
    stmts ss
  in
  Cpp_ir.Decl.map_bodies (fun s ss -> body s.params ss) d

