(* The moved-value validator on reuse arms: a token is consumed once, and
   nothing reads its local after; what was taken out of the local before
   is not read of it. *)

open Names
open Crane_plugin

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

let id = Id.of_string
let mk_call = Cpp_ir.Build.call
let v x : expr = Local (id x)
let tree : ty = Entity_application (GlobRef.VarRef (id "tree"), [], [])

(* [tree::node_crane_reuse(args)], the token first. *)
let reuse args = mk_call (Type_member (tree, Base.Generated_name.companion (id "node") "reuse")) args

(* [std::get<tree::Node>(t.v_mut())], the alternative [t] holds. *)
let alternative t : expr = Variant_get (Member (tree, id "Node"), Some (mk_call (Access (Dot, v t, id "v_mut")) []))

(* [std::get<tree::Node>(t.v_mut()).f], a field of the alternative [t] holds. *)
let field t f : expr = Access (Dot, alternative t, id f)

(* [%a0.first] applied to [pair], instantiated (a foreign call). *)
let projection f pair : expr =
  Foreign
    ( Call,
      { custom = GlobRef.VarRef (id f);
        types = [];
        values = [pair];
        yields = None;
        pieces = [Value 0; Text ("." ^ f)] } )

(* A frame pushed onto a stack, as a loop saving its continuation does. *)
let push args = mk_call (Access (Dot, v "_stack", id "push_back")) [Braced args]

(* A match on [t] whose one branch binds [fields] into it. *)
let match_ t fields body : stmt =
  let binding x : Cpp_ir.Lowered.phase Cpp_ir.Stmt.Match.field_binding =
    {name = id x; type_ = Auto; used = true; binder = None}
  in
  Match
    ( {expr = mk_call (Access (Dot, v t, id "v_mut")) []; access = Dot; owned = true; flat = false},
      [ { ctor_type = Member (tree, id "Node");
          var = None;
          field_bindings = List.map binding fields;
          extra_conditions = [];
          body } ],
      None )

let check ?counted name body expected =
  let found = List.map Id.to_string (Ownership_ir.Move_check.moved_reads ?counted body) in
  if found <> expected then (
    Printf.eprintf "move_check: %s: found [%s]\n" name (String.concat "; " found);
    exit 1 )

let decl x e : stmt = Bind_variable (id x, Declare (Auto, None), e)

let () =
  check "fields taken out, then the storage"
    [ decl "l" (Move (Dereference (field "t" "a0")));
      decl "k" (Move (field "t" "a1"));
      Return (Some (reuse [Move (v "t"); Move (v "l"); v "k"])) ]
    [];
  check "the token consumed twice"
    [ Expression (reuse [Move (v "t"); v "k"]);
      Return (Some (reuse [Move (v "t"); v "k"])) ]
    ["t"];
  check "the local read after its storage is rebuilt"
    [ decl "n" (reuse [Move (v "t"); v "k"]);
      Return (Some (mk_call (Access (Dot, v "t", id "v")) [])) ]
    ["t"];
  check "the local read beside its token"
    [Return (Some (reuse [Move (v "t"); mk_call (Access (Dot, v "t", id "v")) []]))]
    ["t"];
  check "a child cell handed over, then read"
    [ decl "xs" (Move (Dereference (field "t" "a1")));
      decl "n" (reuse [Move (field "t" "a1"); v "xs"]);
      Return (Some (field "t" "a1")) ]
    ["t"];
  check "a child cell handed over, a sibling field read"
    [ decl "n" (reuse [Move (field "t" "a1"); Move (field "t" "a0")]);
      Return (Some (v "n")) ]
    [];
  check "the local assigned afresh after its storage is rebuilt"
    [ decl "n" (reuse [Move (v "t"); v "k"]);
      Bind_variable (id "t", Existing, v "n");
      Return (Some (v "t")) ]
    [];
  check "a field read through a binding after its local is moved"
    [ Structured_binding (Borrowed, [id "a0"; id "a1"], alternative "t");
      Expression (push [Move (v "t")]);
      Expression (push [v "a0"]) ]
    ["t"];
  check "a field read through a binding beside a move of its local"
    [Structured_binding (Borrowed, [id "a0"], alternative "t"); Expression (push [Move (v "t"); v "a0"])]
    ["t"];
  check "a local copied, then a field moved out of it, in one initialiser"
    [Structured_binding (Borrowed, [id "a0"], alternative "t"); Expression (push [v "t"; Move (v "a0")])]
    [];
  check "a local moved and a field read in a call's arguments"
    [Structured_binding (Borrowed, [id "a0"], alternative "t"); Expression (mk_call (v "f") [v "t"; Move (v "a0")])]
    ["t"];
  check "a field moved out through a binding, then the storage"
    [ Structured_binding (Borrowed, [id "a0"; id "a1"], alternative "t");
      decl "l" (Move (v "a0"));
      Return (Some (reuse [Move (v "t"); Move (v "l")])) ]
    [];
  check "a field handed over through a binding beside its storage"
    [Structured_binding (Borrowed, [id "a0"], alternative "t"); Return (Some (reuse [Move (v "t"); Move (v "a0")]))]
    ["t"];
  check "two bindings into one local, one moved and the other read"
    [Structured_binding (Borrowed, [id "a0"; id "a1"], alternative "t"); Expression (push [Move (v "a0")]);
      Return (Some (v "a1"))]
    [];
  check "a binding into a computed value"
    [ Structured_binding (Borrowed, [id "a0"], mk_call (v "f") [v "t"]);
      Expression (push [Move (v "t")]);
      Return (Some (v "a0")) ]
    [];
  check "a match's field read after its scrutinee is moved"
    [match_ "t" ["a0"] [Expression (push [Move (v "t")]); Return (Some (v "a0"))]]
    ["t"];
  check "a match's field read after a binding of the same name"
    [match_ "t" ["a0"]
      [Structured_binding (Borrowed, [id "a0"], mk_call (v "f") []); Expression (push [Move (v "t")]); Return (Some (v "a0"))]]
    [];
  check "a reference declared to a field, read after its local is moved"
    [ Bind_variable (id "r", Declare (Reference (Lvalue, Auto), None), field "t" "a0");
      Expression (push [Move (v "t")]);
      Return (Some (v "r")) ]
    ["t"];
  check "a copy of a field, read after its local is moved"
    [decl "c" (field "t" "a0"); Expression (push [Move (v "t")]); Return (Some (v "c"))]
    [];
  check "each component taken out of a pair through its instantiated projection"
    [Expression (push [projection "first" (Move (v "p")); projection "second" (Move (v "p"))])]
    []

(* A shared variant's field lies in its counted block, which a frame the
   value is moved into keeps: a later element of that frame may read it, but
   not a call beside the move, nor anything after. *)
let () =
  let check name = check ~counted:(fun _ -> true) name in
  let frame args = mk_call (Access (Dot, v "_stack", id "push_back"))
    [Local_aggregate {struct_ = id "_call_f"; type_args = []; values = args}] in
  check "a shared variant's field read by the frame its value is moved into"
    [match_ "t" ["a0"] [Expression (frame [Move (v "t"); v "a0"])]]
    [];
  check "a shared variant's field moved twice into a frame"
    [match_ "t" ["a0"] [Expression (frame [Move (v "a0"); v "a0"])]]
    ["t"];
  check "a shared variant read whole by the frame it is moved into"
    [match_ "t" ["a0"] [Expression (frame [Move (v "t"); v "t"])]]
    ["t"];
  check "a shared variant's field read by a call beside a move of its value"
    [match_ "t" ["a0"] [Expression (mk_call (v "f") [Move (v "t"); v "a0"])]]
    ["t"];
  check "a shared variant's field read after the frame its value is moved into"
    [match_ "t" ["a0"] [Expression (frame [Move (v "t")]); Return (Some (v "a0"))]]
    ["t"]

(* A callable's parameters and body against the convention its plan
   states: [f] owns [a] and lends [b]. *)
let () =
  let f = GlobRef.VarRef (id "f") in
  let decided =
    Core_plan.Callable_abi.decide
      ~callables:[Core_plan.Callable_abi.of_head ~modes:[Cpp_ir.Param_mode.owned; Cpp_ir.Param_mode.lent] ~callee:f ~scheme:None []]
      ~assumed:[] ~instance_methods:[] ()
  in
  let cref : ty = Reference (Lvalue, Const tree) in
  let convention name params body expected =
    let found = Option.map List.length (Ownership_ir.Move_check.convention_violations decided f params body) in
    if found <> Some expected then (
      Printf.eprintf "move_check: %s: %s violations, expected %d\n" name
        (match found with Some n -> string_of_int n | None -> "no plan's") expected;
      exit 1 )
  in
  convention "as the plan has them" [(id "a", tree); (id "b", cref)]
    [Return (Some (mk_call (v "g") [Move (v "a"); v "b"]))] 0;
  convention "an owned parameter declared by reference" [(id "a", cref); (id "b", cref)] [] 1;
  convention "a lent parameter moved out of" [(id "a", tree); (id "b", cref)] [Return (Some (Move (v "b")))] 1;
  convention "a lent parameter's name declared again and moved"
    [(id "a", tree); (id "b", cref)]
    [decl "b" (v "a"); Return (Some (Move (v "b")))]
    0;
  convention "a parameter the plan does not pass" [(id "a", tree)] [] 1;
  convention "a lent parameter declared by value" [(id "a", tree); (id "b", tree)] [] 1;
  if Ownership_ir.Move_check.convention_violations decided (GlobRef.VarRef (id "unplanned")) [] [] <> None then (
    prerr_endline "move_check: a callable with no plan has a convention";
    exit 1 )

(* A reference bound into a local is not read after the local is given a
   new value: the storage it names is gone.  A pointer local given a new
   value leaves what it pointed at; a reference bound after the assignment
   names the new value. *)
let () =
  let stale name body expected =
    let found = List.map (fun (a, b) -> Id.to_string a ^ "@" ^ Id.to_string b) (Ownership_ir.Move_check.stale_references body) in
    if found <> expected then (
      Printf.eprintf "move_check: %s: stale [%s]\n" name (String.concat "; " found);
      exit 1 )
  in
  let next = mk_call (v "next") [] in
  stale "read after the local is assigned"
    [match_ "t" ["a0"] [Bind_variable (id "t", Existing, next); Return (Some (v "a0"))]]
    ["a0@t"];
  stale "read before it is not"
    [match_ "t" ["a0"] [decl "x" (v "a0"); Bind_variable (id "t", Existing, next); Return (Some (v "x"))]]
    [];
  stale "nor read through a pointer given a new value"
    [ Bind_variable (id "t", Declare (Pointer tree, None), Unary (Address_of, v "u"));
      match_ "t" ["a0"] [Bind_variable (id "t", Existing, next); Return (Some (v "a0"))] ]
    [];
  stale "nor bound again after it"
    [ match_ "t" ["a0"] [Bind_variable (id "t", Existing, next); match_ "t" ["a0"] [Return (Some (v "a0"))]] ]
    []

(* A parameter's recorded mode against the type it is declared at: the form
   the type spells, an ownership the form can have, the receiver a pointer
   and no other parameter one. *)
let () =
  let module M = Cpp_ir.Param_mode in
  let agree name m (ty : ty) expected =
    if (M.disagreement m ty = None) <> expected then (
      Printf.eprintf "move_check: mode %s: expected %s\n" name (if expected then "agreement" else "a disagreement");
      exit 1 )
  in
  let cref : ty = Reference (Lvalue, Const tree) in
  agree "lent at const &" M.lent cref true;
  agree "lent by value" M.lent tree false;
  agree "owned at const &" (M.make Owned By_const_reference) cref false;
  agree "copied by value" M.copied tree true;
  agree "const value" M.const_copied (Const tree) true;
  agree "forwarded at F &&" M.forwarded (Reference (Forwarding, tree)) true;
  agree "receiver at a pointer" M.receiver (Pointer (Const tree)) true;
  (* A raw-pointer typed mapping's canonical type is a pointer value. *)
  agree "value at a pointer" M.copied (Pointer tree) true;
  agree "receiver by value" M.receiver tree false;
  if M.value_type M.lent cref <> tree || M.value_type M.const_copied (Const tree) <> tree then (
    prerr_endline "move_check: a mode's value type keeps its declarator";
    exit 1 );
  if M.declare By_const_reference tree <> cref then (
    prerr_endline "move_check: a lent parameter is not declared at const &";
    exit 1 )
