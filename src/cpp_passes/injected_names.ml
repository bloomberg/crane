(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** In a struct's own body, a type it declares is named bare.  See
    [injected_names.mli]. *)

open Names

type ty = Cpp_ir.Lowered.Type.t

(* Whether [args] are the parameters [params], in order. *)
let own_parameters (params : _ Cpp_ir.Template.parameters) (args : ty list) =
  List.length params = List.length args
  && List.for_all2
       (fun (_, p) (a : ty) -> match a with Variable (Index (_, Some x) | Named x) -> Id.equal p x | _ -> false)
       params args

let in_struct params (s : Cpp_ir.Lowered.phase Cpp_ir.Struct.t) =
  let own (r : GlobRef.t) args = GlobRef.UserOrd.equal r s.ref_ && own_parameters params args in
  let type_ =
    Cpp_ir.Types.map (function
      | Member ((Entity_application (r, args, []) | In_namespace (_, Entity_application (r, args, []))), x)
        when own r args ->
        Named (x, [])
      | t -> t )
  in
  let rec m () = Cpp_ir.Map.make ~expr:(fun e -> Cpp_ir.Map.expr (m ()) e) ~stmt:(fun st -> Cpp_ir.Map.stmt (m ()) st) ~type_ () in
  (* A member defined out of line is defined where no bare name reaches. *)
  let member ((f, _, _) as mem : _ Cpp_ir.Field.member) =
    match f with Out_of_line_declaration _ -> mem | _ -> Cpp_ir.Map.member (m ()) mem
  in
  {s with fields = List.map member s.fields}

let rec transform_decl (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  match d with
  | Namespace (w, ds) -> Namespace (w, List.map transform_decl ds)
  | Template (params, c, Struct s) -> Template (params, c, Struct (in_struct params s))
  | Struct s -> Struct (in_struct s.type_params s)
  | d -> d
