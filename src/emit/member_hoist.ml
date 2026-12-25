(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names
open Cpp_ir.Grammar

type decl = Cpp_ir.Lowered.Decl.t
type member = Cpp_ir.Lowered.phase Field.member

(** The member [f] as one that can be declared in its struct and defined
    after it, if it is one. *)
let out_of_line : Cpp_ir.Lowered.phase Field.t -> Cpp_ir.Lowered.phase Out_of_line.t option = function
  | Method m -> Some (Method m)
  | Destructor body -> Some (Destructor body)
  | _ -> None

(** Whether a member names a global satisfying [p], in its signature or in
    its body: a type's head or the namespace qualifying it, a value, a
    method, a projection, a concept and the instance it is applied to.

    Asked as a predicate rather than answered with the set of everything the
    member names: the caller only ever wants to know whether the member
    crosses the cycle, and a walk that stops at the first hit cannot be read
    as anything else. *)
let field_names ?(body_only = false) (p : GlobRef.t -> bool) ((f, _, _) as m : member) : bool =
  let found = ref false in
  let note r = if p r then found := true in
  let ty t =
    ignore
      (Cpp_ir.Types.map
         (fun (t : Cpp_ir.Lowered.Type.t) ->
           (match t with Entity_application (r, _, _) | In_namespace (r, _) -> note r | _ -> ());
           t )
         t );
    t
  in
  let rec ex (e : Cpp_ir.Lowered.Expr.t) =
    ( match e with
    | Entity (r, _, _) | Method_call {method_ = r; _} | Method_value {method_ = r; _}
    | Projection {projection = r; _} | Projection_value r | Project (_, r, _) ->
      note r
    | Concept_application (r1, r2, _) ->
      note r1;
      note r2
    | _ -> () );
    Cpp_ir.Map.expr (rw ()) e
  and st s = Cpp_ir.Map.stmt (rw ()) s
  and rw () = Cpp_ir.Map.make ~expr:ex ~stmt:st ~type_:ty () in
  ( if body_only then
      match out_of_line f with
      | Some o -> ignore (Cpp_ir.Map.out_of_line (Cpp_ir.Map.make ~expr:ex ~stmt:st ~type_:Fun.id ()) o)
      | None -> ()
    else ignore (Cpp_ir.Map.member (rw ()) m) );
  !found

(** [split_struct ~names d] is [d] with the members that name a global
    satisfying [names] left as declarations, paired with their definitions,
    to be written once every struct those globals name is complete.
    [enclosing] is the nearest named namespace around [d], which the hoisted
    definitions are qualified by; [body_only] is {!split_named}'s.

    A mutually recursive group of inductives has no order in which each struct
    can be written whole: [Tree::leaf] takes a [List<Branch>] by value, which
    needs [Branch] complete, and [Branch::branch0] takes a [Tree] the same
    way.  A member that names no sibling is left where it is -- both because
    it does not have to move, and because moving it would take its return type
    out of the struct's scope, where a nested name like [variant_t] no longer
    resolves. *)
let rec split_struct ?(body_only = false) ?enclosing ~(names : GlobRef.t -> bool) (d : decl) : decl * decl list =
  let split_struct ?(enclosing = enclosing) d = split_struct ~body_only ?enclosing ~names d in
  match d with
  | Template (tps, cstr, inner) ->
    let inner, defs = split_struct inner in
    (Template (tps, cstr, inner), defs)
  | Namespace (r, decls) ->
    (* What the struct below is spelled under from outside.  Only the nearest
       one: a member is written [Outer::inner::m], and anything further out is
       already in scope where the definition lands. *)
    let enclosing = match r with None -> enclosing | Some _ -> r in
    let decls, defs =
      List.fold_right
        (fun d (decls, defs) ->
          let d, ds = split_struct ~enclosing d in
          (d :: decls, ds @ defs) )
        decls ([], [])
    in
    (Namespace (r, decls), defs)
  | Struct s ->
    let defs = ref [] in
    let fields =
      List.map
        (fun ((f, vis, tag) as m : member) : member ->
          match out_of_line f with
          | Some o when field_names ~body_only names m ->
            let def : decl = Member_definition {owner = s.ref_; enclosing; type_params = s.type_params; member = o} in
            defs := def :: !defs;
            (Out_of_line_declaration o, vis, tag)
          | _ -> m )
        s.fields
    in
    (Struct {s with fields}, List.rev !defs)
  | _ -> (d, [])

(** [declared_only d] is [d] with the body of every member it declares and
    defines out of line dropped: what writing [d] itself, rather than its
    out-of-line definitions, names. *)
let rec declared_only : type p. p Decl.t -> p Decl.t =
 fun d ->
  match d with
  | Template (tps, cstr, inner) -> Template (tps, cstr, declared_only inner)
  | Namespace (r, decls) -> Namespace (r, List.map declared_only decls)
  | Struct s -> Struct (struct_declared_only s)
  | Merged_struct_members s -> Merged_struct_members (struct_declared_only s)
  | _ -> d

and struct_declared_only : type p. p Struct.t -> p Struct.t =
 fun s ->
    let declared ((f, vis, tag) as m : p Field.member) : p Field.member =
      match f with
      | Out_of_line_declaration (Method m) -> (Out_of_line_declaration (Method {m with body = []}), vis, tag)
      | Out_of_line_declaration (Destructor _) -> (Out_of_line_declaration (Destructor []), vis, tag)
      | _ -> m
    in
    {s with fields = List.map declared s.fields}

(** [split_named ?body_only ~names decls] is [decls] with every member that
    names a global satisfying [names] left as a declaration, its definition
    written after all of them. *)
let split_named ?body_only ~names (decls : ('a * decl) list) : ('a * decl) list * ('a * decl) list =
  (* A hoisted definition keeps the payload of the struct it came out of:
     carrying it along is what stops the two lists from being re-zipped by
     position once one of them has grown. *)
  List.fold_right
    (fun (x, d) (structs, defs) ->
      let d, ds = split_struct ?body_only ~names d in
      ((x, d) :: structs, List.map (fun d -> (x, d)) ds @ defs) )
    decls ([], [])

(* The group is the set of globals the declarations themselves declare; a
   member naming any of them is hoisted, and every hoisted definition goes
   after all of the group's structs. *)
let split_group (decls : ('a * decl) list) : ('a * decl) list =
  let group =
    List.fold_left
      (fun acc (_, d) -> match Cpp_ir.Globrefs.declared d with Some r -> Core.Ref.Can.Set.add r acc | None -> acc)
      Core.Ref.Can.Set.empty decls
  in
  let structs, defs = split_named ~names:(fun r -> Core.Ref.Can.Set.mem r group) decls in
  structs @ defs

(* The expressions [body] holds, at any depth. *)
let expressions_in (body : Cpp_ir.Lowered.Stmt.t list) =
  let count = ref 0 in
  let rec visitor =
    { Cpp_ir.Children.expr =
        (fun e ->
          incr count;
          Cpp_ir.Children.expr visitor e );
      stmt = (fun s -> Cpp_ir.Children.stmt visitor s);
      type_ = ignore }
  in
  List.iter visitor.stmt body;
  !count

(* The most expressions a method returning one is written in its struct
   with. *)
let inline_limit = 12

(** Whether a method of this body is worth a call: more than the return of
    one small expression, which a caller in another unit should see. *)
let worth_a_call (body : Cpp_ir.Lowered.Stmt.t list) =
  match body with [] -> false | [Return _] -> expressions_in body > inline_limit | _ -> true

(** Whether the member [m] of a struct that is no template can be defined in
    the implementation file: nothing its caller deduces is left to its
    definition, and its return type, which comes ahead of the struct's name
    there, names nothing by the struct's scope. *)
let definable_apart : Cpp_ir.Lowered.phase Out_of_line.t -> bool = function
  | Destructor _ -> true
  | Method m ->
    let deduced : Cpp_ir.Lowered.Type.t -> bool = function
      | Auto | Decltype_auto | Polymorphic_callable _ | Reference (Forwarding, _) -> true
      | _ -> false
    in
    let of_the_struct : Cpp_ir.Lowered.Type.t -> bool = function
      | Named _ | Promoted_member _ -> true
      | _ -> false
    in
    m.type_params = []
    && (not m.is_conversion)
    && (not (Cpp_ir.Types.exists (fun t -> deduced t || of_the_struct t) m.return_type))
    && not (List.exists (fun (_, t) -> Cpp_ir.Types.exists deduced t) m.params)

(* A member defined in another file than its struct is no [constexpr]
   function, which every unit calling it would have to define. *)
let apart : Cpp_ir.Lowered.phase Out_of_line.t -> Cpp_ir.Lowered.phase Out_of_line.t = function
  | Method m -> Method {m with no_pure = true}
  | Destructor _ as d -> d

let split_apart (decls : ('a * decl) list) : ('a * decl) list * ('a * decl) list =
  let rec split enclosing (d : decl) : decl * decl list =
    match d with
    | Namespace (r, decls) ->
      let enclosing = match r with None -> enclosing | Some _ -> r in
      let decls, defs = List.split (List.map (split enclosing) decls) in
      (Namespace (r, decls), List.concat defs)
    | Struct ({type_params = []; constraint_ = None; _} as s) ->
      let member ((f, vis, tag) as m : member) : member * decl list =
        let moved o : member * decl =
          let member = apart o in
          ( (Out_of_line_declaration member, vis, tag),
            Member_definition {owner = s.ref_; enclosing; type_params = []; member} )
        in
        match f with
        (* Defined after its group already: {!already_apart} moves the
           definition. *)
        | Out_of_line_declaration o when definable_apart o -> ((Out_of_line_declaration (apart o), vis, tag), [])
        | Method {body; _} | Destructor body -> (
          match out_of_line f with
          | Some o when definable_apart o && worth_a_call body ->
            let m, def = moved o in
            (m, [def])
          | _ -> (m, []) )
        | _ -> (m, [])
      in
      let fields, defs = List.split (List.map member s.fields) in
      (Struct {s with fields}, List.concat defs)
    | _ -> (d, [])
  in
  let already_apart : decl -> decl option = function
    | Member_definition ({type_params = []; member; _} as md) when definable_apart member ->
      Some (Member_definition {md with member = apart member})
    | _ -> None
  in
  List.fold_right
    (fun (x, d) (stay, go) ->
      match already_apart d with
      | Some d -> (stay, (x, d) :: go)
      | None ->
        let d, defs = split None d in
        ((x, d) :: stay, List.map (fun d -> (x, d)) defs @ go) )
    decls ([], [])
