(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An argument a mapping splices more than once, evaluated once.  See
    [cpp_shared_args.mli]. *)

open Names

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

(* The record a field read reads from: a projection's call on the record
   alone, before {!Erasure.lower_projections} makes it the field read. *)
let field_read_of : expr -> expr option = function
  | Project (e, _, _) | Access (_, e, _) | Projection {record = e; args = []; _} -> Some e
  | Call (_, Entity (r, _, (None | Some {inline = None; _})), [e]) when Base.Table.is_projection r -> Some e
  | _ -> None

(* Whether evaluating [e] a second time costs nothing and does nothing. *)
let rec free_to_repeat (e : expr) =
  match e with
  | Local _ | Literal _ | Enum_value _ | Numeral _ -> true
  (* A global named, not a mapping's text: a constant is an object already
     initialised, and reading it again neither costs nor does anything. *)
  | Entity (_, _, (None | Some {inline = None; _})) -> true
  (* A cast the seam may still find to be none, of something free. *)
  | Dereference e | Any_cast (_, e) -> free_to_repeat e
  | e -> ( match field_read_of e with Some e -> free_to_repeat e | None -> false )

(* The template of a mapping that splices some argument more than once. *)
let repeating_template : expr -> Cpp_ir.Foreign.template option = function
  | Entity (_, _, Some {inline = Some t; _}) when not (Cpp_ir.Foreign.linear t) -> Some t
  | _ -> None

(* Whether [e] names an object that outlives the statement: a variable,
   [this], a member of one, or a move of one -- an xvalue, which binding by
   value would move from before the statement reads it.  Anything else is a
   computation, and nothing says a computation's result outlives the
   statement: [std::max(b, 1)] returns a reference to one of its own
   temporaries, and so may any mapping's text or function returning a
   reference.  Such an argument is bound by value: a prvalue initialises the
   local in place, and a reference is copied out while it is still live. *)
let rec names_storage (e : expr) =
  match e with
  | Local _ | This -> true
  | Dereference e | Move e | Member (e, _) -> names_storage e
  | e -> ( match field_read_of e with Some e -> names_storage e | None -> false )

(* What a call to an operation mapping ({!Base.Mapping_operation}) needs to
   know of it: how many times its body names each argument, the positions
   of the arguments it writes or replaces in place, and whether it is a
   [PureOperation]. *)
type operation = {splices : int -> int; in_place : int list; pure : bool}

let operation_of r =
  if not (Base.Table.is_mapped_operation r) then None
  else
    let op = Base.Mapping_operation.find r in
    Some
      { splices = Base.Mapping_operation.splices op;
        in_place = Base.Mapping_operation.in_place_positions op;
        pure = op.Base.Mapping_operation.purity = Base.Mapping_operation.Pure }

let operation : expr -> operation option = function
  | Entity (r, _, Some {inline = Some _; _}) -> operation_of r
  | _ -> None

type storage = By_value | By_reference

type 'a preparation = {before : stmt list; prepared : 'a}

(* A moved operand needs a value of its own. Otherwise an operand naming
   storage can be held by reference. *)
let operand_storage (a : expr) =
  match a with Move _ -> By_value | _ -> if names_storage a then By_reference else By_value

(* Decide which computing operands to name before expanding the mapping.
   A pure operation with pure operands can leave single uses in place.
   Other operations sequence their computing operands, except when one
   operand is the only computation and the mapping splices it once. *)
let prepare_operation_args fx fresh bind discard {splices; in_place; pure} (args : expr list) : expr list =
  let computing = List.filter (fun (_, a) -> not (free_to_repeat a)) (List.mapi (fun i a -> (i, a)) args) in
  match computing with
  | [] -> args
  | [(i, _)] when splices i = 1 -> args
  | _ ->
    let sequence = not pure || List.exists (fun (_, a) -> Effects.may_have_effect fx a) computing in
    List.mapi
      (fun i a ->
        if free_to_repeat a then a
        else
          match splices i with
          | 0 ->
            if Effects.may_have_effect fx a then discard a;
            a
          | 1 when not sequence -> a
          | uses ->
            let x = fresh a in
            let storage = operand_storage a in
            bind storage x a;
            (* A [Take] spliced once can move from a value temporary.
               In-place operands must reach the text as lvalues. *)
            if storage = By_value && uses = 1 && not (List.mem i in_place)
            then Move (Local x)
            else Local x)
      args

(* [e] with each argument it must evaluate once named, at every position [e]
   evaluates unconditionally; [bind x a] binds [x] to [a] ahead of [e], in
   evaluation order. *)
let rec name_args preparations fx fresh bind discard (e : expr) : expr =
  if not (Cpp_ir.Variables.evaluates_operands e) then e
  else
    let e = Cpp_ir.Map.expr (Cpp_ir.Map.make ~expr:(name_args preparations fx fresh bind discard) ~stmt:Fun.id ~type_:Fun.id ()) e in
    match e with
    | Call (sg, f, args) -> (
      match (operation f, repeating_template f) with
      | Some op, _ ->
        let op, prepared =
          match f with
          | Entity (r, _, _) ->
            let splices, prepared = Structured_operation.prepare_splices r ~values:args in
            ({op with splices}, prepared)
          | _ -> (op, None)
        in
        let args = prepare_operation_args fx fresh bind discard op args in
        let preparation = Option.map (Structured_operation.register preparations) prepared in
        Call ({sg with preparation}, f, args)
      | None, Some t ->
        let named =
          List.mapi
            (fun i a ->
              if Cpp_ir.Foreign.evaluations t i > 1 && not (free_to_repeat a) then (
                let x = fresh a in
                bind (if names_storage a then By_reference else By_value) x a;
                (Local x : expr) )
              else a )
            args
        in
        Call (sg, f, named)
      | None, None -> e )
    | _ -> e

(* The type a local holding the value of [a] is declared at: a mapping's
   text computing a plain value names the value's type
   ({!Base.Table.text_value_type}); anything else is [auto]. *)
let local_type (a : expr) : Cpp_ir.Lowered.Type.t =
  match Base.Table.text_value_type a with Some t -> t | None -> Auto

(* Whether a match template evaluates its scrutinee as its first act: it
   names [%scrut] before any branch. *)
let scrutinee_first template =
  match Str.search_forward (Str.regexp_string "%scrut") template 0 with
  | i -> not (Base.Common.contains_substring (String.sub template 0 i) "%br")
  | exception Not_found -> false

(* What [prepare bind discard] makes of the expressions at their current
   evaluation site, and the statements it bound ahead of them.  The caller
   places the statements and the expressions together, in order. *)
let preparing prepare =
  let before = ref [] in
  let bind storage x a =
    let ty : Cpp_ir.Lowered.Type.t =
      match storage with By_value -> local_type a | By_reference -> Reference (Forwarding, Auto)
    in
    before := (Cpp_ir.Typed.bind x ty a : stmt) :: !before
  in
  let discard a = before := Expression a :: !before in
  let prepared = prepare bind discard in
  {before = List.rev !before; prepared}

let prepare_expr preparations fx fresh e = preparing (fun bind discard -> name_args preparations fx fresh bind discard e)

(* The arguments of an operation bound to a variable, as {!name_args}
   prepares those of one called in an expression. *)
let prepare_block preparations fx fresh (b : Cpp_ir.Lowered.phase Cpp_ir.Grammar.Foreign_block.t) =
  preparing (fun bind discard ->
      let values = List.map (name_args preparations fx fresh bind discard) b.values in
      match operation_of b.custom with
      | Some op -> prepare_operation_args fx fresh bind discard op values
      | None -> values )

(* Only the expression this statement evaluates once, as its first act,
   can place prepared bindings directly in front of the statement. *)
let in_stmt preparations fx fresh (s : stmt) : stmt list =
  let place make e =
    let {before; prepared} = prepare_expr preparations fx fresh e in
    before @ [make prepared]
  in
  match s with
  | Return (Some e) -> place (fun e -> Return (Some e)) e
  | Expression e -> place (fun e -> Expression e) e
  | Bind_variable (y, t, e) -> place (fun e -> Bind_variable (y, t, e)) e
  | Foreign_block b ->
    let {before; prepared} = prepare_block preparations fx fresh b in
    before @ [Foreign_block {b with values = prepared}]
  | If i -> place (fun condition -> If {i with condition}) i.condition
  (* A mapped match whose template reads its scrutinee before any branch,
     as [bool]'s [if (%scrut) ...]. *)
  | Custom_match m when scrutinee_first m.template ->
    place (fun scrutinee -> Custom_match {m with scrutinee}) m.scrutinee
  | s -> [s]

(* A global's initialiser is an expression with no statement to put a
   binding in front of, so when it splices an argument more than once it is
   computed by an immediately invoked lambda that binds the argument first:
   GMP's [N.modulo] text [(%b == 0 ? %a : %a % %b)] with an arithmetic [%a]
   has branches of two different expression-template types, which do not
   make one conditional.  The lambda returns the variable's own type, not the
   deduced one: a deduced expression template would refer to the locals it
   has just destroyed.  An initialiser with nothing to bind needs no
   lambda. *)
let in_init preparations fx fresh (v : Cpp_ir.Lowered.phase Cpp_ir.Decl.Variable.t) : Cpp_ir.Lowered.phase Cpp_ir.Decl.Variable.t =
  match prepare_expr preparations fx fresh v.init with
  | {before = []; prepared} -> {v with init = prepared}
  | {before; prepared} ->
    {v with init = Cpp_ir.Build.iife (Some v.type_) (before @ [Return (Some prepared)])}

(* What a local holding the value of [e] is called: after the function or
   field [e] reads, [f] for a function, or [value]. *)
let rec hint (e : expr) =
  match e with
  | Call (_, f, _) -> hint f
  | Entity (r, _, _) | Own_member (r, _) | Project (_, r, _) | Projection_value r
  | Method_call {method_ = r; _} | Projection {projection = r; _} ->
    Base.Table.safe_basename_of_global r
  | Scope (_, x, _) | Type_member (_, x) | Member (_, x) | Access (_, _, x) | Access_call (_, _, x, _) -> x
  | Dereference e | Move e -> hint e
  | Lambda _ -> Id.of_string "f"
  | _ -> Id.of_string "value"

(* The globals [d] may name without qualification, as values or types: a
   local of the same name would hide them.  A projection is read through
   its record or its instance, never bare. *)
let bare_globals d =
  let found = ref Id.Set.empty in
  let note r = found := Id.Set.add (Base.Table.safe_basename_of_global r) !found in
  let rec expr (e : expr) =
    ( match e with
    | (Entity (r, _, _) | Own_member (r, _)) when not (Base.Table.is_projection r) -> note r
    | _ -> () );
    Cpp_ir.Children.expr v e
  and type_ (t : Cpp_ir.Lowered.Type.t) =
    ( match t with
    | Entity_application (r, _, _) -> note r
    | _ -> () );
    Cpp_ir.Children.type_children type_ t
  and v : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr; stmt = (fun s -> Cpp_ir.Children.stmt v s); type_} in
  Cpp_ir.Children.decl v d;
  !found

(* Fresh names avoid every name declared or read in a block seen so far,
   each block noted before its statements are rewritten, every global the
   declaration names bare, and C++'s reserved words. *)
let transform_decl preparations d =
  let fx = Effects.of_decl d in
  let used = ref (bare_globals d) in
  let note_ids stmts =
    used := Id.Set.union !used (Id.Set.of_list (Cpp_ir.Variables.declared stmts @ Cpp_ir.Variables.free_in_body stmts))
  in
  let fresh e =
    let base = Id.to_string (hint e) in
    let base =
      if Base.Generated_name.plain base && not (Base.Common.is_reserved_cpp_name base)
      then base
      else "value"
    in
    let rec pick k =
      let x = Id.of_string (if k = 0 then base else base ^ string_of_int k) in
      if Id.Set.mem x !used then pick (k + 1) else x
    in
    let x = pick 0 in
    used := Id.Set.add x !used;
    x
  in
  let rec block stmts =
    note_ids stmts;
    List.concat_map (fun s -> in_stmt preparations fx fresh (stmt s)) stmts
  and stmt s = Cpp_ir.Map.stmt (children ()) s
  and expr e = Cpp_ir.Map.expr (children ()) e
  and children () = Cpp_ir.Map.make ~stmts:block ~expr ~stmt ~type_:Fun.id () in
  let rec inits (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
    match d with
    | Variable v -> Variable (in_init preparations fx fresh v)
    | Template (ps, c, d) -> Template (ps, c, inits d)
    | Namespace (x, ds) -> Namespace (x, List.map inits ds)
    | d -> d
  in
  inits (Cpp_ir.Map.decl (children ()) d)
