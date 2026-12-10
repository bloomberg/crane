(* A declared template head read as an ABI plan: every parameter's origin
   and write policy, and a scheme variable found by identity wherever the
   head put it. *)

open Crane_plugin
open Core_plan.Callable_abi

let check name cond =
  if not cond then (
    Printf.eprintf "callable_abi: %s\n" name;
    exit 1 )

let callee = Names.GlobRef.VarRef (Names.Id.of_string "f")
let id = Names.Id.of_string

let () =
  let scheme = Core.Scheme.Id.fresh callee ~arity:2 in
  let var i = Option.get (Core.Scheme.Var.of_tvar scheme i) in
  (* A dictionary first, the second variable, the first moved last with a
     default, a deduced callable, and a parameter the declaration made up. *)
  let abi =
    of_head ~callee ~scheme:(Some scheme)
      ~minted:
        [ (Base.Common.tc_instance_id 0, Instance_param 0);
          (Base.Common.tvar_id 2, Scheme_param 2);
          (Base.Common.fun_tparam_id 0, Callable_param 0);
          (Base.Common.tvar_id 1, Scheme_param 1) ]
      [ (Typename, Base.Common.tc_instance_id 0);
        (Typename, Base.Common.tvar_id 2);
        (Callable_declared ([], Void), Base.Common.fun_tparam_id 0);
        (Typename, id "CraneP0");
        (Typename_default Void, Base.Common.tvar_id 1) ]
  in
  let origins = List.map (fun p -> p.origin) (template_head abi) in
  check "origins"
    ( match origins with
    | [From_instance 0; From_scheme v2; From_callable 0; Derived _; From_scheme v1] ->
      Core.Scheme.Var.equal v2 (var 2) && Core.Scheme.Var.equal v1 (var 1)
    | _ -> false );
  check "policies"
    ( List.map (fun p -> p.write) (template_head abi)
      |> function
      | [Writable; Writable; Deduce_only; Writable; Defaulted _] -> true
      | _ -> false );
  check "a variable is found where the head put it"
    (Option.map (fun p -> Template_param.position p.id) (parameter_of_var abi (var 1)) = Some 4
     && Option.map (fun p -> Template_param.position p.id) (parameter_of_var abi (var 2)) = Some 1);
  check "valid" (validate abi = []);
  (* The origin is what the builder recorded, not what the name says: a
     parameter spelled as a variable's is none without the record, and one
     spelled otherwise is the variable recorded. *)
  let other = of_head ~callee ~scheme:(Some scheme) [(Typename, Base.Common.tvar_id 1)] in
  check "an unrecorded T1 is no variable"
    (match template_head other with [{origin = Derived _; _}] -> true | _ -> false);
  let renamed =
    of_head ~callee ~scheme:(Some scheme) ~minted:[(id "A", Scheme_param 2)]
      [(Typename, id "A")]
  in
  check "a recorded A is its variable"
    ( match template_head renamed with
    | [{origin = From_scheme v; _}] -> Core.Scheme.Var.equal v (var 2)
    | _ -> false );
  (* A plan of a callable Crane does not generate states its scheme. *)
  let f = foreign ~callee ~scheme:(Some scheme) () in
  check "foreign plans one writable parameter per variable"
    ( List.map (fun p -> (p.origin, p.write)) (template_head f)
      |> function
      | [(From_scheme a, Writable); (From_scheme b, Writable)] ->
        Core.Scheme.Var.equal a (var 1) && Core.Scheme.Var.equal b (var 2)
      | _ -> false );
  (* How the value parameters are passed is part of the head. *)
  let owned = of_head ~modes:[Cpp_ir.Param_mode.owned; Cpp_ir.Param_mode.lent] ~callee ~scheme:(Some scheme) [] in
  let borrowed = of_head ~modes:[Cpp_ir.Param_mode.lent; Cpp_ir.Param_mode.lent] ~callee ~scheme:(Some scheme) [] in
  check "the parameter modes are part of the plan"
    (modes owned = Some [Cpp_ir.Param_mode.owned; Cpp_ir.Param_mode.lent] && not (equal owned borrowed));
  check "a foreign plan does not say how it passes" (modes f = None)

(* A plan records why its convention omits a variable, and a call reads the
   variables it keeps, and those its dictionaries stand at, from the plan. *)
let () =
  let scheme = Core.Scheme.Id.fresh callee ~arity:4 in
  let var i = Option.get (Core.Scheme.Var.of_tvar scheme i) in
  (* [M] at 1 is a class carrier, 2 and 3 are mentioned, 4 is not. *)
  let omitted v =
    match Core.Scheme.Var.ordinal v with
    | 1 -> Some Class_carrier
    | 4 -> Some Unmentioned
    | _ -> None
  in
  let f = foreign ~omitted ~kept:(fun v -> omitted v = None) ~callee ~scheme:(Some scheme) () in
  check "an omitted variable is not kept" (not (keeps f (var 1)) && not (keeps f (var 4)));
  check "a mentioned variable is kept" (keeps f (var 2) && keeps_tvar f 3);
  check "a variable the plan does not know is kept" (keeps_tvar f 9);
  check "dictionaries stand at the omitted variables up to the last mentioned"
    (List.map Core.Scheme.Var.ordinal (dictionary_carriers f) = [1]);
  check "omissions are part of the plan"
    (not (equal f (foreign ~kept:(fun v -> omitted v = None) ~callee ~scheme:(Some scheme) ())))

let () =
  check "generation rejects an undecided local ABI"
    (match require_local_plans undecided with
    | () -> false
    | exception e when CErrors.is_sync_anomaly e -> true);
  require_local_plans (decide ~callables:[] ~assumed:[] ~instance_methods:[] ())
