(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A value moved once into the next statement, computed there.  See [single_uses.mli]. *)

open Names
open Cpp_ir.Grammar

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type decl = Cpp_ir.Lowered.Decl.t
type phase = Cpp_ir.Lowered.phase

module Map = Cpp_ir.Map
module Uses = Cpp_ir.Variables.Uses
open Local_facts

(* Single uses inlined: see [single_uses.mli]. *)
let decl (d : decl) : decl =
  let fx = Effects.of_decl d in
  let body params return_type (ss : stmt list) =
    let decls = Hashtbl.create 16 in
    let declare x (t : ty) = Hashtbl.replace decls x (match Hashtbl.find_opt decls x with Some _ -> None | None -> Some t) in
    List.iter (fun (x, t) -> declare x t) params;
    let rec note (s : stmt) =
      ( match s with
      | Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), _) | Declare (x, t, _) | Declare_value_initialized (x, t) ->
        declare x t
      | s -> List.iter (fun x -> Hashtbl.replace decls x None) (bound_otherwise s) );
      Cpp_ir.Children.stmt nv s
    and nv : phase Cpp_ir.Children.visitor = {expr = (fun e -> Cpp_ir.Children.expr nv e); stmt = note; type_ = ignore} in
    List.iter note ss;
    let type_of (e : expr) : ty option =
      match e with
      | Move (Local y) | Local y -> ( match Hashtbl.find_opt decls y with Some t -> t | None -> None )
      | Call ({yields = Typed t; _}, _, _) -> Some t
      | Foreign (_, {yields = Some t; _}) -> Some t
      | _ -> None
    in
    (* One type, however it is held: {!Base.Type_util.cpp_ty_eq}, a custom
       type spelled as one of its arguments (an erased [itree E A] is [A]),
       and a mapping's instantiated text or a named C++ type compared part
       by part. *)
    let rec same (a : ty) (b : ty) =
      Base.Type_util.cpp_ty_eq a b
      ||
      let as_argument (t : ty) =
        match t with
        | Entity_application (g, xs, _) | Foreign {custom = g; types = xs; _} -> (
          match Base.Type_util.spelled_as_argument g with Some k -> List.nth_opt xs k | None -> None )
        | _ -> None
      in
      match (as_argument a, as_argument b) with
      | Some a', _ -> same a' b
      | _, Some b' -> same a b'
      | None, None ->
      match (a, b) with
      | (Const a | In_namespace (_, a)), b | b, (Const a | In_namespace (_, a)) -> same a b
      | Entity_application (g, xs, _), Entity_application (g', ys, _) ->
        GlobRef.CanOrd.equal g g' && List.compare_lengths xs ys = 0 && List.for_all2 same xs ys
      | Foreign f, Foreign f' ->
        GlobRef.CanOrd.equal f.custom f'.custom && List.compare_lengths f.types f'.types = 0 && List.for_all2 same f.types f'.types
      | External (n, xs), External (n', ys) -> String.equal n n' && List.compare_lengths xs ys = 0 && List.for_all2 same xs ys
      | Named (n, xs), Named (n', ys) -> Id.equal n n' && List.compare_lengths xs ys = 0 && List.for_all2 same xs ys
      | _ -> a = b
    in
    (* An element a pure operation reads out of a view ([arr[i]], the read
       view's element, or [*p], what it points to): a copy of it, which the next statement may make
       where it moves the variable, sparing the move. *)
    let element_read (init : expr) = Option.has_some (view_read init) in
    (* A value an operation mapping's structured body makes: a call or a
       construction. *)
    let made (init : expr) =
      match init with Mapped_operation (_, (Call _ | Named_call _ | Converting_construct _)) -> true | _ -> false
    in
    let fits (b : phase Binding.t) init =
      match b with
      | Declare_deduced _ -> true
      | Declare ((Reference _ | Auto), _) -> false
      (* The binder of a read is declared at the type of the element the
         view holds, and of a made value at the type it is made at: the
         operation's result type. *)
      | Declare _ when element_read init -> true
      | Declare (t, _) when made init -> ( match t with Erased _ | Any -> false | _ -> true )
      | Declare (t, _) -> (
        match type_of init with Some t' -> same t' t | None -> false )
      | _ -> false
    in
    let movable (init : expr) =
      match init with Move _ | Call _ | Foreign (Call, _) -> true | _ -> element_read init || made init
    in
    (* Whether [b] declares its variable by value at the type [returns]. *)
    let returned_as returns (b : phase Binding.t) =
      match (b, returns) with
      | (Declare (t, _) | Declare_deduced (Typed t, _)), Some r -> (
        match t with Reference _ | Auto | Decltype_auto -> false | t -> same t r )
      | _ -> false
    in
    let moved_in (e : expr) =
      let acc = ref [] in
      let rec go (e : expr) =
        (match e with
         | Move (Local y) -> acc := y :: !acc
         (* A lambda takes what it captures by move where it is made. *)
         | Lambda l -> acc := l.moved @ !acc
         | _ -> ());
        Cpp_ir.Subterms.expr ~expr:go ~stmts:(fun _ -> ()) e
      in
      go e;
      !acc
    in
    (* The value [s] computes other than into [x], and [s] computing
       another: the variable assigned is no use of the value. *)
    let value_of x (s : stmt) : (expr * (expr -> stmt)) option =
      match s with
      | Return (Some e) -> Some (e, fun e -> Return (Some e))
      | Expression e -> Some (e, fun e -> Expression e)
      | Bind_variable (z, b, e) when not (Id.equal x z) -> Some (e, fun e -> Bind_variable (z, b, e))
      | Assign ((Local z as l), e) when not (Id.equal x z) -> Some (e, fun e -> Assign (l, e))
      | _ -> None
    in
    (* [s] with its one read of [x], a move's operand at a place always
       evaluated, the value [init], where every operand evaluated beside it
       is free of effects and the value and the rest of the statement share
       no variable either of them moves: a read and a move of it would be
       unsequenced. *)
    let substituted x init (s : stmt) : stmt option =
      match value_of x s with
      | None -> None
      | Some (e, rebuild) ->
        let others = List.filter (fun y -> not (Id.equal x y)) (Cpp_ir.Variables.free_in_expr e) in
        let moved = moved_in init @ moved_in e in
        if
          List.exists
            (fun y -> List.exists (Id.equal y) others && List.exists (Id.equal y) moved)
            (Cpp_ir.Variables.free_in_expr init)
        then None
        else
          Option.map rebuild
            (rewrite_read x e ~beside:(Effects.effect_free fx) ~at:(fun (e : expr) ->
                 match e with Move (Local y) when Id.equal x y -> Some init | _ -> None ))
    in
    let rec stmts returns (ss : stmt list) : stmt list = after_each returns (Uses.suffixes ss)
    (* Each statement with the uses of those after it, which inlining into
       the statement leaves as they are. *)
    and after_each returns : (stmt * Uses.t Lazy.t) list -> stmt list = function
      (* A variable declared at the return type, returned at once: the
         value initialises the result as it did the variable.  Not a
         variable moved from, which [return std::move(z);] would keep from
         being the result itself, nor a mapping's block assigning the
         variable. *)
      | (Bind_variable (x, b, init), _) :: ((Return (Some (Local y | Move (Local y))) : stmt), after) :: rest
        when Id.equal x y && returned_as returns b
             && (match init with Move (Local _) | Foreign (Statements, _) -> false | _ -> true) ->
        after_each returns (((Return (Some init) : stmt), after) :: rest)
      | (Bind_variable (x, b, init) as d, _) :: (s, after) :: rest when movable init && fits b init -> (
        let after_s = Lazy.force after in
        match
          if Uses.is_read x after_s || Uses.is_written x after_s then None else substituted x init s
        with
        | Some s -> after_each returns ((s, after) :: rest)
        | None -> Map.stmt (rw returns) d :: after_each returns ((s, after) :: rest) )
      | (s, _) :: rest -> Map.stmt (rw returns) s :: after_each returns rest
      | [] -> []
    and expr returns (e : expr) : expr =
      match e with
      | Lambda l -> Lambda (Map.lambda (rw l.return_type) l)
      | e -> Map.expr (rw returns) e
    and rw returns =
      Map.make ~stmts:(stmts returns) ~expr:(expr returns) ~stmt:(fun s -> Map.stmt (rw returns) s) ~type_:Fun.id ()
    in
    stmts (Some return_type) ss
  in
  Cpp_ir.Decl.map_bodies (fun s ss -> body s.params s.return_type ss) d

