(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A global call as Core elaborates it.  See [elaborated_call.mli]. *)

type role =
  | Dictionary
  | Erased_dictionary
  | Regular
  | Excess
  | Dropped

type operand = Core.Expr.t * role

type dictionary_order =
  | Source_order
  | Reversed

type t = {
  callee : Names.GlobRef.t;
  callee_type : Core.Type.t;
  args : Core.Expr.t list;
  roles : role list;
  primary : Core.Expr.t list;
  excess : Core.Expr.t list;
  instances : Core.Expr.t list;
  regular : Core.Expr.t list;
  regular_params : Param_pos.regular_params;
  tyargs : Call_tyargs.t;
}

let of_operands ~callee ~callee_type ~dictionaries ~tyargs operands =
  let args, roles = List.split operands in
  let having p = List.filter_map (fun (a, r) -> if p r then Some a else None) operands in
  let instances = having (( = ) Dictionary) in
  {
    callee;
    callee_type;
    args;
    roles;
    primary = having (function Dictionary | Erased_dictionary | Regular -> true | _ -> false);
    excess = having (( = ) Excess);
    instances = (match dictionaries with Source_order -> instances | Reversed -> List.rev instances);
    regular = having (( = ) Regular);
    regular_params =
      Param_pos.regular_params
        (List.filter_map
           (function
             | Regular -> Some `Regular
             | Dictionary | Erased_dictionary -> Some `Dictionary
             | Dropped -> Some `Nothing
             | Excess -> None )
           roles );
    tyargs;
  }

let with_tyargs c tyargs = {c with tyargs}

let same_roles a b =
  Names.GlobRef.UserOrd.equal a.callee b.callee
  && List.equal ( == ) a.args b.args
  && List.equal ( = ) a.roles b.roles

let regular_param c i = Param_pos.of_regular c.regular_params i
let regular_index c p = Param_pos.regular_of c.regular_params p
let dictionary_filled c = Call_tyargs.resolved_from Call_tyargs.Argument_heads c.tyargs

type instantiated = {
  call : t;
  reading : Call_tyargs.t;
  tys : Core.Phase.frozen Base.Core_util.Var_types.t;
  callee_type_at_call : Core.Type.t;
  params : Param_pos.subst Param_pos.params;
  params_orig : Param_pos.orig Param_pos.params;
  subst_index_of_orig : Param_pos.orig Param_pos.pos -> Param_pos.subst Param_pos.pos option;
}

let instantiate call ~reading ~at_call ~expand ~erased =
  let tys = Call_tyargs.by_variable reading in
  let subst = at_call tys in
  let callee_type_at_call = subst call.callee_type in
  let params_orig = Param_pos.orig_params ~expand call.callee_type in
  {
    call;
    reading;
    tys;
    callee_type_at_call;
    params = Param_pos.subst_params ~expand callee_type_at_call;
    params_orig;
    subst_index_of_orig = Param_pos.subst_of_orig ~erased:(fun t -> erased (subst t)) params_orig;
  }

let same_reading a b =
  let ordinals vs = List.map Core.Scheme.Var.ordinal vs in
  let evidences =
    Call_tyargs.[Written; Argument_types; Argument_heads; Expected_result; Eta_parameter]
  in
  Base.Core_util.Var_types.equal (Call_tyargs.by_variable a) (Call_tyargs.by_variable b)
  && List.equal Int.equal (ordinals (Call_tyargs.holes a)) (ordinals (Call_tyargs.holes b))
  && List.equal Int.equal (ordinals (Call_tyargs.beyond_extent a)) (ordinals (Call_tyargs.beyond_extent b))
  && List.for_all (fun e -> Call_tyargs.resolved_from e a = Call_tyargs.resolved_from e b) evidences

let same_instantiation a b =
  Names.GlobRef.UserOrd.equal a.call.callee b.call.callee
  && List.equal ( = ) a.call.roles b.call.roles
  && same_reading a.call.tyargs b.call.tyargs
  && same_reading a.reading b.reading
  && Base.Core_util.eq_core_type a.callee_type_at_call b.callee_type_at_call

let at_call inst call =
  if not (Names.GlobRef.UserOrd.equal inst.call.callee call.callee && List.equal ( = ) inst.call.roles call.roles)
  then invalid_arg "Elaborated_call.at_call";
  {inst with call = {call with tyargs = inst.call.tyargs}}

type static_projection = {
  instance : int;
  operands : (int * Core.Type.t option) list;
  missing : Core.Type.t list;
  codomain : Core.Type.t option;
}

let same_static_projection a b =
  Int.equal a.instance b.instance
  && List.equal
       (fun (i, t) (j, u) -> Int.equal i j && Option.equal Base.Core_util.eq_core_type t u)
       a.operands b.operands
  && List.equal Base.Core_util.eq_core_type a.missing b.missing
  && Option.equal Base.Core_util.eq_core_type a.codomain b.codomain
