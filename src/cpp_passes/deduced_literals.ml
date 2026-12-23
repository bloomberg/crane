(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Literals and the types C++ gives them.  See [deduced_literals.mli]. *)

module It = Cpp_ir.Integer_type

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

(* A literal with a bare spelling: its own type, and the literal spelled
   bare.  A numeral whose mapping offers one ({!Cpp_ir.Grammar.Numeral.t}),
   at its typed mapping's canonical type; an integer of a [<cstdint>] type
   spelled with its macro, which a structured mapping folded to, whose
   value is an [int]; either as the whole of a structured mapping's
   body. *)
let rec contextual (e : expr) : (ty * expr) option =
  match e with
  | Mapped_operation (r, e) -> Option.map (fun (t, b) -> (t, (Mapped_operation (r, b) : expr))) (contextual e)
  | Numeral (r, ({bare = Some b; _} as n)) when Base.Mapping_plan.is_type_head r ->
    Some (Base.Mapping_plan.cpp_type (Base.Mapping_plan.find r) [], Numeral (r, {n with text = b; bare = None}))
  | Literal (Integer (((I64 | U64) as t), v)) when It.fits I32 v -> Some (External (It.spelling t, []), Literal (Integer (I32, v)))
  | _ -> None

(* [e] spelled bare where it is a literal with a bare spelling. *)
let bare (e : expr) : expr = match contextual e with Some (_, b) -> b | None -> e

let string_object s : expr option =
  Option.map
    (fun g : expr ->
      let text = Pstring.to_string s in
      let count : expr list = if String.contains text '\000' then [Literal (Int (String.length text))] else [] in
      Converting_construct (Entity_application (g, [], []), Literal (Characters s) :: count))
    (Base.Mapping_plan.mapped_prim_string ())

(* The value type a deduced binding of [e] is declared at, where [e] may be
   a proxy of that value ({!Base.Table.may_be_proxy}): GMP's
   [mpz_class(q) + 1] deduces an expression template that refers to the
   temporary [mpz_class(q)], dead once the declaration ends. *)
let proxy_value_type (stated : ty option) (e : expr) : ty option =
  if not (Base.Table.may_be_proxy e) then None
  else
    let rec bare (t : ty) = match t with Const t -> bare t | t -> t in
    let stated = Option.map bare stated in
    match stated with
    | Some t when Base.Table.duplicates_value t -> Some t
    | _ -> Option.bind (Base.Table.text_value_type e) (fun t -> if Base.Table.duplicates_value t then Some t else None)

let stated_type : Cpp_ir.Lowered.Value_type.t -> ty option = function Typed t -> Some t | _ -> None

(* [e] with each proxy of a value it is built from ({!proxy_value_type})
   constructed at that value's type: where C++ deduces the type of a text
   built from a proxy, as a lambda of no stated result does
   [std::make_pair(m, mpz_class(s) + 1)], it deduces a pair holding the
   expression template, which outlives the temporary [mpz_class(s)]. *)
let rec materialise_proxies (e : expr) : expr =
  match proxy_value_type None e with
  | Some t -> Converting_construct (t, [e])
  | None -> (
    match e with
    | Mapped_operation (r, e) -> Mapped_operation (r, materialise_proxies e)
    | Foreign (u, fr) -> Foreign (u, {fr with values = List.map materialise_proxies fr.values})
    | Call (c, (Entity (_, _, Some {inline = Some _; _}) as f), args) -> Call (c, f, List.map materialise_proxies args)
    | e -> e )

let transform_decl (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  let object_of s = Option.get (string_object s) in
  let strings = Option.has_some (Base.Mapping_plan.mapped_prim_string ()) in
  let rec fe (e : expr) : expr =
    match e with
    | Lambda ({return_type = None; _} as l) -> Lambda (Cpp_ir.Map.lambda (rw ~deduced:true) l)
    | _ -> Cpp_ir.Map.expr (rw ~deduced:false) e
  and fs ~deduced (s : stmt) : stmt =
    match s with
    | Return (Some (Literal (String s))) when deduced && strings -> Return (Some (object_of s))
    | Bind_variable (x, (Declare_deduced _ as b), Literal (String s)) when strings -> Bind_variable (x, b, object_of s)
    | Bind_variable (x, Declare_deduced (vt, binder), e)
      when Option.has_some (proxy_value_type (stated_type vt) e) ->
      Bind_variable (x, Declare (Option.get (proxy_value_type (stated_type vt) e), binder), fe e)
    | Return (Some e) when deduced && Base.Table.may_be_proxy e -> Return (Some (materialise_proxies (fe e)))
    | Bind_variable (x, (Declare_deduced _ as b), e) when Base.Table.may_be_proxy e ->
      Bind_variable (x, b, materialise_proxies (fe e))
    | _ -> Cpp_ir.Map.stmt (rw ~deduced) s
  and rw ~deduced = Cpp_ir.Map.make ~expr:fe ~stmt:(fs ~deduced) ~type_:Fun.id () in
  Cpp_ir.Map.decl (rw ~deduced:false) d
