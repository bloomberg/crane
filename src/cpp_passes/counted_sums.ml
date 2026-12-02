(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A loop that adds a constant once per count is the sum.  See
    [counted_sums.mli]. *)

open Names
module V = Cpp_ir.Variables

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type ty = Cpp_ir.Lowered.Type.t

let value (e : expr) = Structured_operation.literal_value e

let is_local x (e : expr) = match e with Local y -> Id.equal x y | _ -> false

(* The unsigned integer type [t] is, whose arithmetic is modular. *)
let unsigned (t : ty) =
  match t with
  | External (s, []) ->
    List.find_opt
      (fun i -> Cpp_ir.Integer_type.(signed i = Some false && String.equal (spelling i) s))
      Cpp_ir.Integer_type.all
  | _ -> None

(* [x = x + c], as the variable and the constant, through the mapping that
   wrote the addition: rebuilt by the function returned. *)
let step (s : stmt) : (Id.t * expr * (expr -> expr)) option =
  let added x (e : expr) =
    match e with
    | Binary (Add, a, c) when is_local x a -> Some c
    | Binary (Add, c, a) when is_local x a -> Some c
    | _ -> None
  in
  match s with
  | Bind_variable (x, Existing, e) -> (
    match e with
    | Mapped_operation (r, e') ->
      Option.map (fun c -> (x, c, fun e -> (Mapped_operation (r, e) : expr))) (added x e')
    | e -> Option.map (fun c -> (x, c, Fun.id)) (added x e) )
  | _ -> None

let countdown n (s : stmt) =
  match s with
  | Bind_variable (n', Existing, (Binary (Subtract, a, one) | Mapped_operation (_, Binary (Subtract, a, one))))
    when Id.equal n n' && is_local n a ->
    value one = Some Z.one
  | _ -> false

(* The sum of the loop [while (n != 0) body]: [x], the constant [c] and the
   addition's rebuild. *)
let sum unsigned_locals (cond : expr) (body : stmt list) =
  match cond with
  | Binary (Not_equal, Local n, zero) when value zero = Some Z.zero && Id.Map.mem n unsigned_locals -> (
    let added =
      match body with
      | [a; d] when countdown n d -> step a
      | [d; a] when countdown n d -> step a
      | _ -> None
    in
    match added with
    | Some (x, c, rebuild)
      when (not (Id.equal x n)) && Id.Map.mem x unsigned_locals
           && (match value c with Some v -> Z.geq v Z.zero | None -> false) ->
      Some (n, x, c, rebuild)
    | _ -> None )
  | _ -> None

let product n (c : expr) : expr = if value c = Some Z.one then Local n else Binary (Multiply, Local n, c)

let rec stmts unsigned_locals (ss : stmt list) : stmt list =
  let go = stmts unsigned_locals in
  match ss with
  | [] -> []
  | (Bind_variable (x', (Declare _ as d), b) as s) :: (While (cond, body) as w) :: rest -> (
    match sum unsigned_locals cond body with
    | Some (n, x, c, rebuild) when Id.equal x x' -> (
      let init = if value b = Some Z.zero then rebuild (product n c) else rebuild (Binary (Add, b, product n c)) in
      (* Returned at once, the sum is the value returned where [x]'s type
         is no narrower than [n]'s, so that it converts it alike. *)
      let width y = Cpp_ir.Integer_type.width (Id.Map.find y unsigned_locals) in
      match rest with
      | [Return (Some (Local x''))] when Id.equal x x'' && width n <= width x -> [Return (Some init)]
      | _ -> (Bind_variable (x, d, init) : stmt) :: zeroed n rest @ go rest )
    | _ -> stmt unsigned_locals s :: go (w :: rest) )
  | (While (cond, body) as w) :: rest -> (
    match sum unsigned_locals cond body with
    | Some (n, x, c, rebuild) ->
      (Bind_variable (x, Existing, rebuild (Binary (Add, Local x, product n c))) : stmt) :: zeroed n rest @ go rest
    | None -> stmt unsigned_locals w :: go rest )
  | s :: rest -> stmt unsigned_locals s :: go rest

(* [n = 0;], unless no path after the loop reads [n]: [rest] ends the
   function and does not read it. *)
and zeroed n rest : stmt list =
  if Loop_shape.ends rest && not (V.mem n (List.concat_map V.free_in_stmt rest)) then []
  else [Bind_variable (n, Existing, Literal (Int 0))]

and stmt unsigned_locals s = Cpp_ir.Map.stmt (children unsigned_locals) s
and expr unsigned_locals e = Cpp_ir.Map.expr (children unsigned_locals) e
and children unsigned_locals =
  Cpp_ir.Map.make ~stmts:(stmts unsigned_locals) ~expr:(expr unsigned_locals) ~stmt:(stmt unsigned_locals) ~type_:Fun.id ()

let transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t =
  Cpp_ir.Decl.map_bodies (fun signature body ->
      let locals = Id.Map.filter_map (fun _ t -> unsigned t) (Local_facts.declared_types signature body) in
      if Id.Map.is_empty locals then body else stmts locals body )
