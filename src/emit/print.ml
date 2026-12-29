(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** Pretty-printing of C++ types, expressions, statements, fields, and
    declarations.

    The last stage of the pipeline: it reads CppIR at the resolved phase
    ({!Cpp_ir.Resolved}), after the passes that settle a declaration
    ({!Cpp_passes.Pipeline.finish}) have run, and turns each node into the [Pp.t]
    of its C++ source.  It runs no compiler pass of its own; what it still
    decides is spelling, the headers a construct needs, and, under
    [CRANE_CHECK_IR], checks that what it writes agrees with what planning
    decided.  Also here: the Meyers singleton accessor, the synthesised
    templates standing for type constructors, and the printing of the
    module-level declarations {!Cpp_ast} leaves unprinted. *)

open Pp
open Names
open Base.Table
open Base.Common
open Unit_plan.Cpp_state
open Unit_plan.Cpp_names

(* Whether the ITree library is loaded but [itree] has no type mapping in
   force: Crane.Monad.ITree, whose mappings are export instances, is not
   imported where the extraction runs. *)
let itree_unmapped () =
  match Nametab.global (Libnames.qualid_of_string "ITree.Core.ITreeDefinition.itree") with
  | itree -> not (Base.Mapping_plan.is_type_head itree)
  | exception Not_found -> false
module I = Cpp_ir

type ty = I.Resolved.Type.t
type expr = I.Resolved.Expr.t
type stmt = I.Resolved.Stmt.t
type decl = I.Resolved.Decl.t
type field = I.Resolved.phase I.Field.t
type foreign = I.Resolved.phase I.Foreign.t
type tparams = I.Resolved.phase I.Template.parameters

(** {2 Pretty-printing C++ syntax.} *)

(** A lambda's capture as decided ({!Cpp_passes.Erasure.decide_captures}); a
    variable whose last use is the capture moves into it. *)
let pp_capture : I.Expr.Written_capture.t -> _ = function
  | Nothing -> str "[]"
  | By_reference -> str "[&]"
  | By_copy {this; moved; copied; once = _} ->
    if moved <> [] then writes_standard "utility";
    let copies = List.map (fun x -> str ", " ++ Id.print x ++ str " = " ++ Id.print x) copied in
    let moves = List.map (fun x -> str ", " ++ Id.print x ++ str " = std::move(" ++ Id.print x ++ str ")") moved in
    str "[=" ++ (if this then str ", this" else mt ()) ++ seq copies ++ seq moves ++ str "]"

(** The operators of an operation mapping's structured body
    ({!Cpp_passes.Structured_operation}), which print their operands by
    precedence; the others keep the spelling they always had. *)
let structured_binop : I.Binary_operator.t -> bool = function
  | Equal | Not_equal | And | Or | Assign -> false
  | _ -> true

(** How tightly [e] binds as an operand: a postfix expression or tighter is
    16, a prefix one 15, a binary one its operator's; a mapping's text, whose
    form nothing knows, 0. *)
let rec expr_precedence (e : expr) =
  match e with
  | Mapped_operation (_, e) -> expr_precedence e
  | Binary (op, _, _) -> I.Binary_operator.precedence op
  | Unary _ | Dereference _ -> 15
  | Literal (Int n) when n < 0 -> 15
  | Literal (Integer (I32, v)) when Z.sign v < 0 && not (Z.equal v (fst (I.Integer_type.range I32))) -> 15
  | Numeral (_, n) when String.length n.text > 0 && n.text.[0] = '-' -> 15
  | Foreign_text s when atomic_text s -> 16
  (* A prefix operator on one value: [*%a0]. *)
  | Foreign (_, {pieces; _})
    when (match List.filter (fun (p : I.Foreign.piece) -> p <> Text "") pieces with
          | [Text op; Value _] -> List.mem (String.trim op) ["*"; "&"; "!"; "-"; "~"]
          | _ -> false) ->
    15
  | Foreign _ | Foreign_text _ -> 0
  | _ -> 16

(* A mapping's text that starts with a prefix operator, [*%arg(r)]: as the
   object of a member access it needs parentheses, [( *r).f], since [.] binds
   tighter. *)
and foreign_prefix_operator (e : expr) =
  match e with
  | Mapped_operation (_, e) -> foreign_prefix_operator e
  | Foreign (_, fr) -> (
    (* Spaced or split as the mapping wrote it: [" *"], or [""; "*"]. *)
    match List.filter (fun (p : I.Foreign.piece) -> p <> Text "") fr.pieces with
    | Text lit :: _ ->
      let lit = String.trim lit in
      String.length lit > 0 && String.contains "*&!-~" lit.[0]
    | _ -> false )
  | _ -> false

(* Text that is one primary expression: a (qualified) name or number, or a
   character literal. *)
and atomic_text s =
  let n = String.length s in
  let name_char c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = ':' in
  (n > 0 && String.for_all name_char s)
  || (n >= 3 && s.[0] = '\'' && s.[n - 1] = '\'' && not (String.contains (String.sub s 1 (n - 2)) '\''))

(* Whether [e] is a mapping's text with an operator of its own outside any
   bracket, [%a0 < %a1]: a blank there, no operand or call having one.  What
   binds to its first operand alone if written before it, [!%scrut], needs
   parentheses around it. *)
let rec open_text (e : expr) =
  match e with
  | Mapped_operation (_, e) -> open_text e
  | Foreign (_, fr) ->
    let depth = ref 0 and found = ref false in
    let text = String.concat "_" (List.map (function I.Foreign.Text s -> s | _ -> "") fr.pieces) in
    String.iter
      (fun c ->
        match c with
        | '(' | '[' | '{' -> incr depth
        | ')' | ']' | '}' -> decr depth
        | ' ' | '\n' -> if !depth = 0 then found := true
        | _ -> () )
      (String.trim text);
    !found
  | _ -> false

(** The C++ source spelling of a unary prefix operator. *)
let spell_unop : I.Unary_operator.t -> _ = function
  | Not -> "!"
  | Address_of -> "&"
  | Negate -> "-"
  | Bit_not -> "~"
  | Increment -> "++"
  | Decrement -> "--"

(** The C++ source spelling of a [double] literal.

    [%h] renders the finite values as hexadecimal floating-point literals, which
    are exact, but renders the infinities and the NaNs as the bare words
    [infinity] and [nan] — not C++ literals at all, and in a declaration named
    after the constant they parse as a self-initialisation.  Those three cases
    are spelled with the compiler builtins instead, which need no include. *)
let spell_double (x : float) : string =
  if Float.is_nan x then "__builtin_nan(\"\")"
  else if x = Float.infinity then "__builtin_inf()"
  else if x = Float.neg_infinity then "-__builtin_inf()"
  else Printf.sprintf "%h" x

(** What is being written needs the header declaring the tagged union an
    inductive's alternatives are stored in, and its accessors. *)
let writes_variant ctx = writes (sn ctx.unit).variant_header



(** A name of Crane's runtime or of the standard library the configuration
    selects, written in full as {!Cpp_ir.Crane_rt} and {!Unit_plan.Cpp_state.sn} spell it:
    every qualifier such a name has is a namespace. *)
let library_name s =
  match List.rev (Str.split (Str.regexp_string "::") s) with
  | base :: rev_namespaces ->
    Base.Cpp_name.name (List.rev_map (fun ns -> Base.Cpp_name.Namespace ns) rev_namespaces) base
  | [] -> Base.Cpp_name.unqualified s

(** {!library_name} as a document. *)
let pp_library_name s = Base.Cpp_name.pp (library_name s)

(** Print a library template applied: [label<s>].

    @param label  the template's name (e.g. [crane::fn] or [std::variant])
    @param s      the pre-rendered type argument list *)
let cpp_angle label s = pp_library_name label ++ str "<" ++ s ++ str ">"

(* A piece of the type mapping [r]'s instantiated text, hole [i] written
   [arg i]: an element hole bare or inside the wrapper decided for it. *)
let pp_type_piece r arg : I.Foreign.piece -> _ = function
  | Text s -> str s
  | Type_argument i | Element (i, None) -> arg i
  | Element (i, Some wrapper) ->
    let element = Pp.string_of_ppcmds (arg i) in
    str
      (String.concat ""
        (List.map
          (fun (p : I.Foreign.wrapper_piece) -> match p with Wrapper_text s -> s | Wrapper_element -> element) wrapper))
  | Value _ | Yields | Result | Statement_end ->
    CErrors.anomaly Pp.(str "the type mapping " ++ GlobRef.print r ++ str " names a value")

let pp_type_pieces r pieces arg =
  let arg i =
    match arg i with
    | Some pp -> pp
    | None ->
      CErrors.anomaly Pp.(str "a type argument the mapping " ++ GlobRef.print r ++ str " names was not supplied")
  in
  prlist (pp_type_piece r arg) pieces

(** Generate N placeholder type arguments (comma-separated ["int"]s). *)
let gen_placeholder_args n =
  String.concat ", " (List.init n (fun _ -> "int"))

(** Print a type variable by de Bruijn index, looking up in [vl]. Falls back to
    [T<n>] if index is out of range.

    Out of range covers both ends: a scope shorter than the type -- a
    declaration read before its own quantifiers are in hand -- leaves the
    variable unnamed, and so does index [0], which is what an unnamed variable
    carries.  Neither is an error here; the fallback spelling is.

    @param vl  list of type variable names (de Bruijn, 1-indexed from the right)
    @param i   1-based de Bruijn index into [vl] *)
let print_cpp_type_var vl i =
  match if i >= 1 then List.nth_opt vl (pred i) else None with
  | Some name -> pp_tvar name
  | None -> str "T" ++ int i


(** Under [CRANE_CHECK_IR], the types the file being written introduced at
    file scope, by the entity each declares. *)
let file_scope_types_written : Core.Ref.Can.Set.t ref = ref Core.Ref.Can.Set.empty

let note_file_scope_name ctx r =
  if Base.Probe.checking () && not ctx.in_struct then
    file_scope_types_written := Core.Ref.Can.Set.add r !file_scope_types_written

(** The type a declaration introduces, by the entity it declares: an
    alias, a wrapper struct.  A struct records itself where it is printed. *)
let rec decl_type_ref : decl -> _ = function
  | Template (_, _, inner) -> decl_type_ref inner
  | Type_alias a -> Some a.name
  | Namespace (Some w, _) -> Some w.ref_
  | _ -> None

let note_file_scope_type ctx d = Option.iter (note_file_scope_name ctx) (decl_type_ref d)

(** The C++ token an {!Cpp_ir.Expr.Access.t} prints as. *)
let pp_obj_access : I.Expr.Access.t -> _ = function Dot -> "." | Arrow -> "->"

(** The pointer [e] dereferences, where it is a dereference, as a mapped
    operation's read too: a member of it is written with [->], which every
    pointer-like type C++ or the runtime declares an [operator*] for
    declares in agreement. *)
let dereferenced : expr -> expr option = function
  | Dereference p | Mapped_operation (_, Dereference p) -> Some p
  | _ -> None

(** The value [r], written [name], as it is read at the position [ctx]
    ({!Unit_plan.Cpp_names.access}). *)
let accessed ctx r name =
  match Unit_plan.Cpp_names.access ctx r with
  | Variable -> name
  | Either_form ->
    (* Reached through a bound module parameter, whose member shape is not
       known here: the argument module may define this value as a static
       data member or -- when it is itself inside a template, as a Meyers
       singleton -- as a nullary accessor.  The generated concept accepts
       both spellings (see [Concepts.pp_requirement]), so the use
       site must accept both too. *)
    let n = string_of_ppcmds name in
    str ("[]{ if constexpr (requires { " ^ n ^ "(); }) return " ^ n ^ "(); else return " ^ n ^ "; }()")
  | Accessor -> name ++ str "()"

(** The C++ identifiers appearing in [text], as whole tokens: what the
    [CRANE_CHECK_IR] oracles read a rendered body's parameters off, to compare
    with what planning reads off its structure. *)
let identifier_tokens text =
  let is_id c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
    || c = '_'
  in
  let out = ref [] and buf = Buffer.create 16 in
  let flush () =
    if Buffer.length buf > 0 then (
      out := Buffer.contents buf :: !out;
      Buffer.clear buf )
  in
  String.iter (fun c -> if is_id c then Buffer.add_char buf c else flush ()) text;
  flush ();
  !out

(** The type variable an alias template abstracts over, and the sentinel used
    to find out whether one is needed at all: rendering the constructor
    applied to it says whether the application is just a head plus this
    argument. *)
let ctor_alias_tvar = Base.Generated_name.role "TcArg"

(** A template synthesised to stand where a type constructor is written as a
    template template argument but has no template name of its own.

    A custom mapping is a {e spelling}, not a template name: [itree] maps to
    [std::shared_ptr<ITree<%t1>>], whose head is [std::shared_ptr] -- a
    template that, applied to the element, gives something else entirely.  A
    template template argument position needs a name that applies correctly,
    so one is introduced: an alias template, [template <typename _A> using
    ITree_tc = std::shared_ptr<ITree<_A>>;].

    A namespace-scope alias cannot name a function template's own parameter,
    so the carrier of [`{TFunctor (fun T => two T (FnBody T))}] -- whose body
    is [two<_CraneTcArg, T1<_CraneTcArg>>] -- has nowhere to be declared as a
    plain alias.  What can be declared there is a holder parameterised over
    exactly those names, with the alias as a member:

      template <template <typename> class _F0> struct C_h {
        template <typename _CraneTcArg> using c = two<_CraneTcArg, _F0<_CraneTcArg>>;
      };

    and the use site writes [C_h<T1>::template c], which is the dependent
    alias the [Member] arm of the type printer already knows how to
    spell.  Its body has the captured names replaced by the holder's own, so
    two declarations that differ only in what they call their parameters
    share one holder. *)
type ctor_alias = Unit_plan.Cpp_state.ctor_alias = {
  base : string;  (** What its name is made from. *)
  holder : Unit_plan.Cpp_state.holder_parameter list option;  (** A holder's parameters, where it is one. *)
  declared : Cpp_ast.declared_in;  (** Where it is declared ({!Leaf_plan.ctor_alias_declared}). *)
  body : string;
      (** The type it abbreviates, as written where it is declared, with the
          sentinel where the template's own parameter goes. *)
  type_ : ty;  (** That type. *)
  vars : Id.t list;  (** The names of the variables it names by index. *)
  uses : tyctor_use list;  (** How its body writes the type constructors in it. *)
}

(** Under [CRANE_CHECK_IR], the templates the file being written spells
    where nothing collects them: what {!Leaf_plan.check_ctor_alias_plan} compares with
    the plan. *)
let ctor_aliases_spelled : ctor_alias list ref = ref []

(** [a] spelled at [ctx]: collected where the position collects
    ({!Unit_plan.Cpp_state.render_ctx.aliases}), and otherwise, under
    [CRANE_CHECK_IR], noted as spelled in the file. *)
let note_ctor_alias_spelled ctx a =
  let add spelled = if not (List.mem a !spelled) then spelled := !spelled @ [a] in
  match ctx.aliases with
  | Some found -> add found
  | None -> if Base.Probe.checking () then add ctor_aliases_spelled

let start_ctor_alias_census () = ctor_aliases_spelled := []

(** The templates the file being written spelled where nothing collected
    them, since the census started; the census starts again. *)
let take_ctor_aliases_spelled () =
  let spelled = !ctor_aliases_spelled in
  ctor_aliases_spelled := [];
  spelled

(** The name of [alias]: a function of its body alone, not a counter.  The
    two files declare the aliases they write independently, so the same body
    has to be the same name in both, and every use names what it meant;
    repeating a [using] with the same definition is legal, which is what
    lets both declare it.  A holder's body names the holders written inside
    it by their names, which are functions of their own bodies, so no order
    of spelling enters any name.  The body is written where the template is
    declared, with the holder's own parameters for what it captures, so the
    digest is over text that is already canonical. *)
let ctor_alias_name a =
  let kind = if Option.has_some a.holder then "_tch_" else "_tc_" in
  a.base ^ kind ^ String.sub (Digest.to_hex (Digest.string a.body)) 0 16

(* The primitive integer type, found by what it is registered as: its short
   name may be a user's own [int] where the extraction runs. *)
let uint63_type () =
  let int63 = "num.int63.type" in
  if Rocqlib.has_ref int63 then Some (Rocqlib.lib_ref int63) else None

(** The constructor a type constructor position writes: an applied type
    there is the eta-expansion of the constructor, whose head is what the
    position wants. *)
let tyctor_constructor : ty -> ty = function Apply (head, _) -> head | t -> t

(** [str_of] up to its first template argument list. *)
let cut_at_argument_list str_of =
  match String.index_opt str_of '<' with
  | Some i -> String.sub str_of 0 i
  | None -> str_of

(* The text an instantiated mapping was instantiated from, each hole the
   placeholder it was written as. *)
let foreign_text (fr : foreign) =
  String.concat ""
    (List.map
       (fun (p : I.Foreign.piece) ->
         match p with
         | Text s -> s
         | Type_argument i -> Printf.sprintf "%%t%d" i
         | Element (i, _) -> Printf.sprintf "%%elem%d" i
         | Value i -> Printf.sprintf "%%a%d" i
         | Yields -> "%ret"
         | Result -> "%result"
         | Statement_end -> ";")
       fr.pieces)

(** The C++ name of the field a projection reads.

    It is the projection's own label, escaped the same way the field was when
    the record's struct was written -- a record with a field named [this] has
    one named [this_], and a projection of it has to say so too. *)
let projection_field_name (r : GlobRef.t) : string =
  Base.Common.modular_rename (label_of_r r)


(** Whether a definition whose eligibility the seam decided
    ({!Cpp_passes.Erasure.decide_constexpr}) may be [constexpr]. *)
let may_be_constexpr : I.Resolved.phase I.Decl.Constexpr.t -> _ = function
  | Eligible -> true
  | Ineligible -> false

(** Whether a rendered document writes a qualifier anywhere in it, its
    template arguments included. *)
let writes_qualifier doc =
  List.exists
    (function
      | Base.Cpp_name.Scope _ -> true
      | Base.Cpp_name.Foreign_text text | Base.Cpp_name.Untagged text -> String.contains text ':')
    (Base.Cpp_name.written doc)

(** What a type is as the qualifier of a member type named through it: a
    template parameter, which defers the lookup, when it is one or is a chain
    of member types through one; a struct otherwise. *)
let rec member_kind : ty -> _ = function
  | Variable _ | Instance _ -> fun s -> Base.Cpp_name.Parameter s
  | Member (t, _) -> member_kind t
  | _ -> fun s -> Base.Cpp_name.Class s

(** The qualifiers a member of the struct being defined out of line is
    written with when it is named outside that struct's body (a [Named] or
    a [Promoted_member] type, the node [t]), or [None] where it is written
    bare.

    A definition written outside its struct ([Owner::f]) qualifies the plain
    names in its signature with [Owner::], which is right for a member and
    wrong for anything else.  An erased type-class field is a case of
    "anything else": the class is at file scope, so its erased face is a
    file-scope [using iptr = std::any;], and some unrelated struct's hoisted
    body must resolve [iptr] to that alias rather than claim it as a member it
    never declared.  The position says which promoted variables' aliases the
    header declares at file scope ({!Unit_plan.Cpp_state.Out_of_line}), which
    the implementation sees through its include; the variable is
    the alias's identity, one alias serving every class field of that name.

    Those aliases only {i withhold} the qualifier, and a file-scope alias
    that a struct also declares as a member still resolves to the member,
    because the body of an out-of-line definition is inside its class's
    scope.  A [Named] type is a constructor struct or the variant alias
    declared in an inductive's struct, a member, never one of them. *)
let member_scopes (ctx : render_ctx) (t : ty) =
  let at_file_scope =
    match t with
    | Promoted_member id -> fun aliases -> Id.Set.mem id aliases
    | Named _ -> fun _ -> false
    | _ -> CErrors.anomaly Pp.(str "member_scopes: neither a named nor a promoted type.")
  in
  match ctx.scope with
  | Some {scope; file_scope_aliases} when (not ctx.in_struct) && not (at_file_scope file_scope_aliases) ->
    Some (List.map (fun s -> Base.Cpp_name.Class s) scope.Core_plan.Scope_plan.qualifier)
  | _ -> None

(** What a member of a struct that is no template is defined outside the
    struct with: [inline] in the header, which many units include, and
    nothing in the implementation, the one unit defining it. *)
let defined_in_header (ctx : render_ctx) =
  match ctx.file with Base.Common.Intf -> str "inline " | Impl -> mt ()

(** A type's name as the type printer writes it: the qualifiers written in
    front of it, the name itself, whether a dependent qualifier in it asks
    for [typename], and whether it is followed by template arguments that
    need the [template] disambiguator. *)
type written_head = {
  outer : Base.Cpp_name.scope list;
  head : Base.Cpp_name.t;
  typename : bool;
  template_keyword : bool;
}

let unqualified_head head = {outer = []; head; typename = false; template_keyword = false}

(** [h] written with template arguments after it if [applied]. *)
let written_head ~applied (h : Unit_plan.Cpp_resolution.head) =
  {outer = h.outer; head = h.head; typename = h.typename; template_keyword = applied && h.templated}

(** The head of the type [Entity_application (r, tys, _)] that no custom mapping inlines,
    [applied] when [tys] is not empty. *)
let glob_head ctx r ~applied = written_head ~applied (Unit_plan.Cpp_names.type_head ctx Glob_head r)

(** The head of the inductive type [In_namespace (r, Entity_application (r, args, _))],
    [applied] when [args] is not empty. *)
let inductive_head ctx r ~applied = written_head ~applied (Unit_plan.Cpp_names.type_head ctx Inductive_head r)

(** [h] written, the [typename] it asks for only if [lead]. *)
let pp_written_head ~lead h =
  (if lead && h.typename then str "typename " else mt ())
  ++ Base.Cpp_name.pp_scopes h.outer
  ++ Base.Cpp_name.pp ~template_keyword:h.template_keyword h.head

(** The spelling of an external type's name: the configured library's vector
    for the standard one. *)
let external_type_name u id_s =
  if String.equal id_s "std::vector" && (sn u).ns <> "std" then "bsl::vector" else id_s

(** Whether [t] names something C++ cannot look into before
    instantiation, so that a member of it is written [typename T::m]: a
    template parameter, a type written through a dependent qualifier, or a
    type whose spelling nothing here inspects. *)
let rec dependent_type ctx (t : ty) =
  let dependent = dependent_type ctx in
  let head_dependent (h : Unit_plan.Cpp_resolution.head) =
    List.exists Base.Cpp_name.dependent_scope h.outer || Base.Cpp_name.dependent h.head
  in
  match t with
  | Variable _ | Instance _ | Promoted_member _ | Carrier_parameter | Type_of _ | Decltype_auto | Auto
  | Polymorphic_callable _ | Foreign _ ->
    true
  | Named (_, args) -> ctx.in_template || List.exists dependent args
  | Void | Any | Erased _ -> false
  | External (_, args) | Variant (_, args) -> List.exists dependent args
  | Function (d, c) -> dependent c || List.exists dependent d
  (* Inside a class template a global may be one of its members. *)
  | Entity_application _ | In_namespace _ when ctx.in_template -> true
  | Entity_application (r, tys, _) ->
    List.exists dependent tys || head_dependent (Unit_plan.Cpp_names.type_head ctx Glob_head r)
  | In_namespace ((GlobRef.IndRef _ as r), Entity_application (r', args, _)) when globref_equal r r' ->
    List.exists dependent args || head_dependent (Unit_plan.Cpp_names.type_head ctx Inductive_head r')
  | In_namespace (r, t) -> dependent t || Base.Cpp_name.dependent (Unit_plan.Cpp_names.inductive_scope ctx r)
  | Member (b, _) -> dependent b
  | Apply (h, args) -> dependent h || List.exists dependent args
  | Rebind (a, b) -> dependent a || dependent b
  | Const t | Pointer t | Reference (_, t) | Shared_pointer t | Decay t | Non_deduced t | Type_constructor t ->
    dependent t

(** Pretty-print a type as C++ source text.

    @param par  whether to parenthesize (for precedence in function types)
    @param vl   type variable names for de Bruijn index lookup

    A {!Cpp_ir.Type.Promoted_member} reaching the printer is one no
    resolution map claimed, so it is rendered as a member of the enclosing
    struct: the bare name inside a struct body, [StructName::id] outside
    one. *)
let rec pp_cpp_type ?(lead = true) ctx par vl (t : ty) =
  let rec pp_rec ?(lead = true) par (t : ty) =
    (* The [typename] a dependent qualifier needs, unless the caller is placing
       this type somewhere the keyword would be wrong: as the base of a longer
       qualified chain, which spells the single leading one itself, or in front
       of a value.  Only this outermost type is affected -- every recursive
       call below takes the default -- so the keywords inside template
       arguments stay where they belong. *)
    let leading_typename = if lead then str "typename " else mt () in
    match t with
    | Variable (Index (i, None)) -> print_cpp_type_var vl i
    | Instance (id, _) -> Id.print id
    | Promoted_member id ->
      (* A [Type]-valued type-class field ([m_carrier] of [Monoid], [Obj] of
         [PreCategory]) cannot be a struct member in C++, so it becomes a type
         requirement in the concept and a [using] declaration in the instance
         struct.  Here it is a reference to that declaration:

           in struct:  using Obj = std::any;
           in .cpp:    DepRecord::Obj my_var = ...;

         The qualifier is only correct for a struct that declares the member.
         An erased field also gets a file-scope [using] of the same name, and a
         hoisted body whose owner is some other struct must resolve to that
         one, not to a member that does not exist. *)
      ( match member_scopes ctx t with
      | Some scopes -> Base.Cpp_name.pp_scopes scopes ++ Id.print id
      | None -> Id.print id )
    | Variable (Index (_, Some id) | Named id) -> Id.print id
    (* A local type reference (e.g., a nested struct inside a module): no
       global qualification, just its identifier.  Can be parameterized like
       a generic type: Leaf<int>.  When generating out-of-struct definitions,
       prepend struct name. *)
    | Named (id, args) ->
      let scopes = Option.default [] (member_scopes ctx t) in
      Base.Cpp_name.pp_scopes scopes ++ Id.print id
      ++ (match args with [] -> mt () | _ -> str "<" ++ pp_list (pp_rec false) args ++ str ">")
    | Non_deduced t ->
      cpp_angle "std::type_identity_t" (pp_rec false t)
    | Rebind (h, x) ->
      writes_obj ();
      cpp_angle Cpp_ir.Crane_rt.rebind (pp_list (pp_rec false) [ h; x ])
    | Carrier_parameter -> str ctor_alias_tvar
    | (Reference _ | Pointer _ | Const _) as t -> pp_declarator t (mt ())
    | Type_of e -> str "decltype(" ++ pp_cpp_expr ctx ([], Id.Set.empty) [] e ++ str ")"
    | Decltype_auto -> str "decltype(auto)"
    | External (id_s, args) ->
      let id_s =
        if String.equal id_s "std::vector" then begin
          writes_standard "vector";
          external_type_name ctx.unit id_s
        end else if String.equal id_s Cpp_ir.Crane_rt.constant_tc then begin
          writes_obj ();
          id_s
        end else if String.equal id_s Cpp_ir.Crane_rt.shared_box || String.equal id_s Cpp_ir.Crane_rt.shared_or then begin
          writes (Base.Table.Runtime Cpp_ir.Crane_rt.shared_variant_header);
          id_s
        end else if String.equal id_s Cpp_ir.Crane_rt.rc then begin
          (* rc.h transitively includes arena.h. *)
          writes_standard "memory";
          id_s
        end else id_s
      in
      ( match args with
        | [] -> str id_s
        | _ -> str id_s ++ str "<" ++ pp_list (pp_rec false) args ++ str ">" )
    (* Erasure markers should never reach the C++ output.  When one does
       survive -- a template argument of [SigT<nat, dummy_prop>] -- it is
       rendered as the erased type. *)
    | Erased _ ->
      writes_obj ();
      pp_library_name Cpp_ir.Crane_rt.obj
    | Entity_application (r, tys, _) ->
      ( match Unit_plan.Cpp_names.inline_custom_text ctx r with
      (* A mapped type is instantiated before it is printed
         ({!Cpp_passes.Erasure.instantiate_foreign}, {!Cpp_passes.Erasure.instantiate_type}
         for one written outside a declaration), and one mapped to nothing
         has no spelling to print: the [Apply] arm writes such a head's
         arguments, and anywhere else it is refused at the seam. *)
      | Some _ when Base.Table.has_no_spelling r && itree_unmapped () ->
        CErrors.user_err
          Pp.(
            strbrk "Crane: " ++ GlobRef.print r
            ++ strbrk " reached the generated code, as it does when the ITree library is used but its mappings \
                      are not in force where Crane Extraction runs: they are export instances. Import \
                      Crane.Monad.ITree (or Crane.Monad.ITreeReified) there." )
      | Some _ when Base.Table.has_no_spelling r ->
        CErrors.anomaly Pp.(str "a type mapped to nothing reached the printer: " ++ GlobRef.print r)
      | Some _ ->
        CErrors.anomaly Pp.(str "a mapped type reached the printer uninstantiated: " ++ GlobRef.print r)
      | None ->
        pp_written_head ~lead (glob_head ctx r ~applied:(tys <> []))
        ++ (match tys with [] -> mt () | l -> str "<" ++ pp_list (pp_rec false) l ++ str ">") )
    | Foreign fr -> pp_foreign ctx (empty_env ()) vl fr
    | Function (d, c) ->
      writes (Base.Table.Runtime Cpp_ir.Crane_rt.fn_header);
      cpp_angle
        Cpp_ir.Crane_rt.fn
        (pp_rec false c ++ pp_par true (pp_list (pp_rec false) d))
    | In_namespace (r, t) ->
      ( match (r, t) with
      | GlobRef.IndRef _, Entity_application (r', args, _)
        when globref_equal r r' ->
        pp_written_head ~lead (inductive_head ctx r' ~applied:(args <> []))
        ++ (match args with [] -> mt () | args -> str "<" ++ pp_list (pp_rec false) args ++ str ">")
      | _ ->
        (* Fallback: generic namespace-qualified type *)
        leading_typename
        ++ Base.Cpp_name.pp_qualifier (fun s -> Base.Cpp_name.Class s) (Unit_plan.Cpp_names.inductive_scope ctx r)
        ++ pp_rec false t )
    | (Member _ | Apply (Member _, _)) as qualified_ty ->
      (* An associated type may itself be an alias template — the carrier of a
         higher-kinded class parameter, [typename I::template C<A>].  It is
         spelled like a plain associated type but for the [template]
         disambiguator and the argument list, so both share this arm. *)
      let base_ty, nested_id, targs =
        match qualified_ty with
        | Member (b, n) -> (b, n, [])
        | Apply (Member (b, n), a) -> (b, n, a)
        | _ -> assert false
      in
      (* DESIGN: Template-dependent type access like 'typename M::Key::t'.
         C++ templates require 'typename' to access nested types from
         dependent base types.  Nested member chains (e.g.,
         [Member (Member (Variable I, base_category), Obj)]) are flattened
         so only a single leading [typename] is emitted — writing
         [typename typename I::base_category::Obj] is invalid C++.

         The chain renderer writes the head of an [In_namespace] or an
         [Entity_application] without its [typename] — the outer [Member]
         provides the single leading [typename].  Template arguments inside
         the base type (e.g., [pair<typename X::t, T1>]) are rendered
         normally, preserving inner [typename] keywords where needed. *)
      (* Render the base of the chain with the ordinary type printer -- it
         already knows how to qualify an inductive with its wrapper struct and
         where the [template] disambiguator goes -- then drop the [typename]
         it may prepend, since the enclosing [Member] emits the single
         leading one. *)
      let pp_chain_base ty = pp_rec ~lead:false false ty in
      let rec pp_qualified_chain (ty : ty) =
        match ty with
        | Member (inner_ty, id) ->
          pp_qualified_chain inner_ty ++ str "::" ++ Id.print id
        | ty -> pp_chain_base ty
      in
      let dependent = dependent_type ctx base_ty in
      (if dependent then leading_typename else mt ())
      ++ Base.Cpp_name.pp_type_qualifier (member_kind base_ty) (pp_qualified_chain base_ty)
      ++ ( if targs = [] then Id.print nested_id
           else
             (if dependent then str "template " else mt ()) ++ Id.print nested_id
             ++ str "<" ++ pp_list (pp_rec false) targs ++ str ">" )
    | Apply (head, args) ->
      (* A non-dependent alias template: the head names it outright.  A head
         with no name -- a constructor [Crane Extract Skip] removed, written
         as nothing, and nothing followed by [<args>] is a syntax error
         ([crane_event_as<<typename I::PROV>>]) -- was replaced by its
         argument at the seam ({!Cpp_passes.Erasure.instantiate_foreign}). *)
      if Base.Probe.checking () then begin
        match head with
        | Entity_application (r, _, _) when Base.Type_util.ref_has_no_cpp_name r ->
          CErrors.anomaly (Pp.str "pp_cpp_type: a nameless constructor applied, not removed at the seam")
        | _ -> ()
      end;
      (* Non-dependent is what the head usually is, but not always: a
         carrier whose body names a template parameter of the enclosing
         declaration has no namespace-scope alias to be, so it is
         synthesised as a member of a holder, spelled [H<T1>::template c].
         That is a dependent qualified name, and applying it yields a type,
         which needs the [typename] the [Member] arm above would have
         given it.  Whether a holder was needed is decided by which names
         the body actually {e writes}, which is not a property of the type's
         shape, so the head says how it was written ([tyctor_head]). *)
      let head_pp, dependent_member =
        match head with
        | Type_constructor t -> tyctor_head t
        | _ -> (pp_rec false head, false)
      in
      (if dependent_member then leading_typename else mt ())
      ++ head_pp ++ str "<" ++ pp_list (pp_rec false) args ++ str ">"
    | Variant (Inline, tys) ->
      writes_variant ctx;
      cpp_angle (sn ctx.unit).variant (pp_list (pp_rec false) tys)
    | Variant (Shared, tys) ->
      writes (Base.Table.Runtime Cpp_ir.Crane_rt.shared_variant_header);
      cpp_angle Cpp_ir.Crane_rt.shared_variant (pp_list (pp_rec false) tys)
    (* The slot a pointer is held in was written down at the seam
       ({!Cpp_passes.Erasure.lower_pointer_slots}): what is left is a pointer -- to
       an inductive only a functor's instantiation knows the representation
       of, the pointer [shared_or_t] is given as its alternative. *)
    | Shared_pointer t ->
      if Base.Probe.checking () && Core_plan.Pointer_slot.of_pointee t = Core_plan.Pointer_slot.Shared then
        CErrors.anomaly (Pp.str "pp_cpp_type: a pointer's slot not chosen (Cpp_passes.Erasure.lower_pointer_slots)");
      writes_standard "memory";
      cpp_angle (sn ctx.unit).shared_ptr (pp_rec false t)
    | Void -> str "void"
    | Any ->
      writes_obj ();
      pp_library_name Cpp_ir.Crane_rt.obj
    | Type_constructor t -> fst (tyctor_head t)
    | Auto | Polymorphic_callable _ -> str "auto"
    | Decay t ->
      writes_standard "type_traits";
      cpp_angle "std::decay_t" (pp_rec false t)
  (* A compound type around a declarator hole [hole]: a pointer or reference
     wraps the hole and leaves the declarator to its referent, and a [const]
     on a pointer or reference qualifies the declarator ([T* const]), while
     one on any other type stays in front of it ([const T&]).  So
     [Const (Pointer t)] is [t* const] and [Pointer (Const t)] [const t*]. *)
  and pp_declarator (t : ty) hole =
    match t with
    | Pointer t -> pp_declarator t (str "*" ++ hole)
    | Reference (Lvalue, t) -> pp_declarator t (str "&" ++ hole)
    | Reference (Forwarding, t) -> pp_declarator t (str "&&" ++ hole)
    | Const ((Pointer _ | Reference _) as t) ->
      (* A reference is never const: a reference to const is
         [Reference (_, Const t)]. *)
      ( match t with
      | Reference _ when Base.Probe.checking () ->
        CErrors.anomaly (Pp.str "pp_cpp_type: a const reference, not a reference to const")
      | _ -> () );
      pp_declarator t (str " const" ++ hole)
    | Const t -> str "const " ++ pp_rec false t ++ hole
    | t -> pp_rec false t ++ hole
  (* A type constructor written as a template template argument, and
     whether it is written as a member of a dependent qualifier -- a
     higher-kinded carrier's [_tcI0::template M], or a holder's
     [H<T1>::template c] -- which, applied, needs [typename]. *)
  and tyctor_head t =
    (* A template template argument is the bare template name.  Ask the type
       for its head rather than rendering it applied and cutting the result
       back: an applied type is a head plus arguments, and for a custom
       mapping the head is the template's own leading text.  An applied type
       here is the eta-expansion of the constructor: its head is what the
       position wants. *)
    let t = tyctor_constructor t in
    match tyctor_written ctx vl t with
    | Some (alias, args) ->
      note_ctor_alias_spelled ctx alias;
      let name = ctor_alias_name alias in
      if Option.has_some alias.holder then
        let arg : Unit_plan.Cpp_state.holder_argument -> _ = function
          | Captured_variable (i, name) -> pp_rec false (Variable (Index (i, name)))
          | Captured_instance id -> Id.print id
        in
        (str name ++ str "<" ++ prlist_with_sep (fun () -> str ", ") arg args ++ str ">::template c", true)
      else (str name, false)
    | None -> (
      match t with
      | Member (base, id) ->
        (* A dependent alias template -- the carrier of a higher-kinded class
           parameter.  Here it names a template rather than a type, so the
           leading [typename] a qualified type would take is wrong; what the
           member needs is [template], which tells the parser the dependent
           name is a template before any argument list is in sight
           ([temp.names]/5).  Without it the name parses as a non-template
           member and the position rejects it. *)
        (pp_rec ~lead:false false base ++ str "::template " ++ Id.print id, true)
      | c -> (template_name c, false) )
  (* The template name a type constructor planned to be written through its
     own head writes, its arguments dropped, per shape: a global or a local
     or external type its name; a mapping its leading text; an inductive in
     its wrapper struct its head, the [template] disambiguator kept, as the
     applied type writes it; a pointer or variant the library template; a
     variable its name.  Any other shape has no template name, and planning
     synthesises a template for it ({!Leaf_plan.ctor_alias_at}). *)
  and template_name (t : ty) =
    match t with
    | (Variable _ | Entity_application (_, [], _) | Named (_, []) | External (_, []) | Foreign {types = []; _})
      as t -> pp_rec false t
    | Entity_application (r, _ :: _, _) -> pp_rec false (Entity_application (r, [], []))
    | Named (id, _ :: _) -> pp_rec false (Named (id, []))
    | External (s, _ :: _) -> pp_rec false (External (s, []))
    | Foreign ({types = _ :: _; _} as fr) ->
      let lead = match fr.pieces with Text lit :: _ -> lit | _ -> foreign_text fr in
      str (cut_at_argument_list lead)
    | In_namespace ((GlobRef.IndRef _ as r), Entity_application (r', _, _)) when globref_equal r r' ->
      pp_written_head ~lead:false (inductive_head ctx r' ~applied:true)
    | In_namespace (r, t) ->
      Base.Cpp_name.pp_qualifier (fun s -> Base.Cpp_name.Class s) (Unit_plan.Cpp_names.inductive_scope ctx r) ++ template_name t
    | Shared_pointer _ ->
      writes_standard "memory";
      pp_library_name (sn ctx.unit).shared_ptr
    | Variant (Inline, _) ->
      writes_variant ctx;
      pp_library_name (sn ctx.unit).variant
    | Variant (Shared, _) ->
      writes (Base.Table.Runtime Cpp_ir.Crane_rt.shared_variant_header);
      pp_library_name Cpp_ir.Crane_rt.shared_variant
    | t ->
      CErrors.anomaly
        Pp.(str "Crane: the type constructor " ++ pp_rec false t
            ++ str " has no template name and no synthesised template.")
  in
  (pp_rec ~lead par t)

(** How the type constructor [t] (the constructor of the template template
    argument written), naming the variables [vl] by index, is written at
    [ctx]: as the plan of the leaf being printed says, or as planning, which
    is spelling it, decides ({!Unit_plan.Cpp_state.tyctor_plan}).  The printer decides
    none: a synthesised template's body is written where the template is
    declared, which only planning renders.  Under [CRANE_CHECK_IR] a
    constructor planning notes twice must be decided alike. *)
and tyctor_written ctx vl t =
  let same u = compare u.constructor t = 0 && u.vars = vl in
  let unplanned what =
    CErrors.anomaly
      Pp.(str "Crane: the type constructor " ++ pp_cpp_type {ctx with tyctors = Planned []} false vl t
          ++ str what)
  in
  match ctx.tyctors with
  | Unplanned -> unplanned " is written where nothing plans how."
  | Deciding {decide; noted} ->
    let alias = decide ctx vl t in
    ( match List.find_opt same !noted with
    | None -> noted := !noted @ [{constructor = t; vars = vl; alias = alias}]
    | Some u ->
      if Base.Probe.checking () && compare u.alias alias <> 0 then
        Base.Probe.violation "constructor alias uses"
          Pp.(str "a type constructor is decided twice, otherwise the second time, where one declaration writes it") );
    alias
  | Planned uses -> (
    match List.find_opt same uses with
    | Some u -> u.alias
    | None -> unplanned " is written by a declaration whose plan does not say how." )

(* A member named after [.] or [->], with the template arguments it writes. *)
and pp_member_name ctx method_name = function
  | [] -> Id.print method_name
  | tys ->
    str "template " ++ Id.print method_name ++ str "<"
    ++ pp_list (pp_cpp_type ctx false []) tys
    ++ str ">"

(** Pretty-print an expression as C++ source.  The central expression
    printer of the module; dispatches on every {!Cpp_ir.Expr.t} form and
    recurses into {!pp_cpp_stmt} for block/statement-valued expressions.

    @param env   name environment: the de Bruijn name list plus the set of
                 identifiers currently in scope
    @param args  arguments accumulated by callers (already pretty-printed) to be
                 applied once the head expression is reached, via [pp_apply_cpp]
    @param t     the expression to render *)
and pp_cpp_expr ctx env args (t : expr) =
  let apply st = pp_apply_cpp st args in
  match t with
  | Local id -> Id.print id
  | Foreign (Block_value capture, fr) ->
    let ret_ty = Pp.string_of_ppcmds (pp_cpp_type ctx false [] (Option.default I.Type.Auto fr.yields)) in
    let result = "_r" in
    let stmts = pp_block_statements ctx env fr ~result in
    pp_capture capture ++ str ("() -> " ^ ret_ty ^ " {")
    ++ fnl ()
    ++ str ("  " ^ ret_ty ^ " " ^ result ^ ";")
    ++ fnl ()
    ++ str (String.concat "\n" (List.map (fun s -> "  " ^ s) stmts))
    ++ fnl ()
    ++ str ("  return " ^ result ^ ";")
    ++ fnl ()
    ++ str "}()"
  | Foreign ((Constant | Call), fr) -> pp_foreign ctx env [] fr
  | Foreign (Statements, fr) ->
    CErrors.anomaly
      Pp.(str "a block's statements written other than as the declaration they assign: " ++ GlobRef.print fr.custom)
  | Entity (x, _, Some {inline = Some _; _}) -> Cpp_ir.Foreign.uninstantiated x
  | Method_value {method_; access; receiver; params; type_args} ->
    let names =
      match params with
      | [_] -> ["_x"]
      | ps -> List.mapi (fun i _ -> "_x" ^ string_of_int i) ps
    in
    let param name ty =
      let ty : ty = Reference (Lvalue, Const (Option.default I.Type.Auto ty)) in
      Pp.string_of_ppcmds (pp_cpp_type ctx false [] ty ++ str (" " ^ name))
    in
    let params_s = String.concat ", " (List.map2 param names params) in
    let call_args = String.concat ", " (List.filteri (fun i _ -> i <> receiver) names) in
    str ("[](" ^ params_s ^ ") { return " ^ List.nth names receiver)
    ++ str (pp_obj_access access)
    ++ pp_member_name ctx (Id.of_string (short_name ctx Term method_)) type_args
    ++ str ("(" ^ call_args ^ "); }")
  | Projection_value r ->
    str "[](const auto &_x) { return _x." ++ str (projection_field_name r) ++ str "; }"
  | Entity (x, tys, _) ->
    let class_ s = Base.Cpp_name.Class s in
    let type_args () = str "<" ++ pp_list (pp_cpp_type ctx false []) tys ++ str ">" in
    (* A name followed by the use's template arguments: one named through a
       qualifier takes the [template] disambiguator, [C::template empty<T>]. *)
    let named n =
      match tys with
      | [] -> Base.Cpp_name.pp n
      | _ -> Base.Cpp_name.pp ~template_keyword:(Unit_plan.Cpp_names.needs_template_keyword ctx n) n ++ type_args ()
    in
    let full_name =
      match x with
      | GlobRef.IndRef _ -> named (inductive_value ctx x)
      | GlobRef.VarRef v -> named (Base.Cpp_name.unqualified (Id.to_string v))
      | _ -> (
        match Unit_plan.Cpp_names.value_reference ctx x with
        | Named_value {name; type_arguments = true} -> named name
        | Named_value {name; type_arguments = false} -> Base.Cpp_name.pp name
        | Record_member {record; type_params} ->
          (* A function inside an eponymous template struct: the struct is
             named with placeholder arguments, and the use's arguments go on
             the function, a static member: [StructName<...>::template
             funcName<Args>]. *)
          let struct_name = short_name ctx Type record in
          let func_name = short_name ctx Term x in
          let placeholder_args = gen_placeholder_args type_params in
          Base.Cpp_name.pp_type_qualifier class_
            (str (String.capitalize_ascii struct_name) ++ str "<" ++ str placeholder_args ++ str ">")
          ++ match tys with [] -> str func_name | _ -> str "template " ++ str func_name ++ type_args () )
    in
    apply (accessed ctx x full_name)
  | Own_member (x, tys) ->
    let name = str (short_name ctx Term x) in
    apply (accessed ctx x (match tys with [] -> name | _ -> name ++ str "<" ++ pp_list (pp_cpp_type ctx false []) tys ++ str ">"))
  (* A callee's text was instantiated as the call's callee, and a template's
     or a block's as the whole call ({!Cpp_passes.Erasure.instantiate_foreign}). *)
  | Call (_, Entity (n, _, Some {inline = Some _; _}), _) -> Cpp_ir.Foreign.uninstantiated n
  | Method_call {method_; access; receiver; type_args; args = method_args} ->
    pp_object ctx env args receiver
    ++ str (pp_obj_access access)
    ++ pp_member_name ctx (Id.of_string (short_name ctx Term method_)) type_args
    ++ str "("
    ++ pp_list (pp_delimited ctx env args) method_args
    ++ str ")"
  | Call (_, Runtime ((Cpp_ir.Crane_rt.Share_child | Cpp_ir.Crane_rt.Share_shared_child) as h), [arg]) -> (
    (* A field read out of a matched value goes to the new node as the cell
       it is in; anything else is the value itself. *)
    match arg with
    | Dereference p -> str (Cpp_ir.Crane_rt.name h) ++ str "(" ++ pp_cpp_expr ctx env args p ++ str ")"
    | _ -> pp_cpp_expr ctx env args arg )
  | Call (_, Dereference e, ts) ->
    (* Call through a dereferenced pointer: deref + invoke pattern.
       Arises from the shared_ptr fixpoint pattern where recursive calls
       dereference the function pointer before invoking. *)
    let args_s = pp_list (pp_delimited ctx env args) ts in
    str "(*" ++ pp_cpp_expr ctx env args e ++ str ")(" ++ args_s ++ str ")"
  | Projection {projection; record; args = projection_args} ->
    pp_member_of ctx env args record (str (projection_field_name projection))
    ++
      (if projection_args = [] then mt () else str "(" ++ pp_list (pp_delimited ctx env args) projection_args ++ str ")")
  | Call (_, f, ts) ->
    let args_s = pp_list (pp_delimited ctx env args) ts in
    let prefix = match f with
      | Entity (GlobRef.IndRef _, _, _)
        when ctx.in_template && writes_qualifier (pp_cpp_expr ctx env args f) ->
        str "typename "
      | _ -> mt ()
    in
    (* A call is a postfix operator: a callee read out of a mapping's
       prefix operator ([*o] of an [optional]) is parenthesised. *)
    prefix ++ pp_object ctx env args f ++ str "(" ++ args_s ++ str ")"
  (* A box is the converting constructor [std::any(e)], so it prints as one. *)
  | Box (ty, e) -> pp_cpp_expr ctx env args (Converting_construct (ty, [ e ]))
  | Converting_construct (ty, ts) ->
    pp_cpp_type ctx false [] ty ++ str "(" ++ pp_construct_args ctx env args ts ++ str ")"
  | Dereference e ->
    let needs_parens = match e with
      | Local _ | This | Call _ | Access _ | Member _ | Project _ | Index _
      | Access_call _ | Method_call _ | Projection _ -> false
      | _ -> true
    in
    if needs_parens then str "*(" ++ pp_cpp_expr ctx env args e ++ str ")"
    else str "*" ++ pp_cpp_expr ctx env args e
  | Move e ->
    writes_standard "utility";
    str (sn ctx.unit).move ++ str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | Forward (ty, e) ->
    writes_standard "utility";
    str (sn ctx.unit).forward
    ++ str "<"
    ++ pp_cpp_type ctx false [] ty
    ++ str ">("
    ++ pp_cpp_expr ctx env args e
    ++ str ")"
  | Lambda {params; type_params = tparams; return_type = ret_ty; body; capture = Written capture; _} ->
    (* A polymorphic function object: the erased positions of a rank-2
       argument are the lambda's own template parameters, so the body says
       [X] where it would otherwise have to guess. *)
    let tparams_str =
      match tparams with
      | [] -> mt ()
      | ids ->
        str "<"
        ++ pp_list (fun id -> str "typename " ++ Id.print id) ids
        ++ str ">"
    in
    (* [mutable] only where it is called at most once, a suspension's thunk:
       elsewhere a closure's captures are [const] in its body, which is what
       lets every copy of a [crane::fn] share one closure. *)
    let mutable_ = match capture with By_copy {once = true; _} -> str " mutable" | _ -> mt () in
    let capture = pp_capture capture ++ tparams_str ++ str "(" in
    let body_s = pp_list_stmt (pp_cpp_stmt ctx env args) body in
    let read = I.Written.reads_as_printed body in
    let params_s =
      pp_list
        (fun (ty, id_opt) ->
          match id_opt with
          | Some id when read id -> pp_cpp_type ctx false [] ty ++ spc () ++ Id.print id
          | _ -> pp_cpp_type ctx false [] ty )
        params
    in
    ( match ret_ty with
    | Some ty ->
      h
        ( capture
        ++ params_s
        ++ str ")"
        ++ mutable_
        ++ str " -> "
        ++ pp_cpp_type ctx false [] ty )
      ++ str " {"
      ++ fnl ()
      ++ body_s
      ++ fnl ()
      ++ str "}"
    | None ->
      (capture ++ params_s ++ str ")" ++ mutable_)
      ++ str " {"
      ++ fnl ()
      ++ body_s
      ++ fnl ()
      ++ str "}" )
  | Allocate (Heap, t) ->
    writes_standard "memory";
    cpp_angle (sn ctx.unit).make_shared (pp_cpp_type ctx false [] t)
  | Allocate (Reusing, t) ->
    (* Perceus reuse factory; only emitted under NonAtomicRc (crane::rc). *)
    cpp_angle Cpp_ir.Crane_rt.make_rc_reusing (pp_cpp_type ctx false [] t)
  | Allocate (Arena_scoped, t) ->
    (* Runtime scoped-arena factory: the arena-aware form of make_shared/make_rc
       for the current pointer flavor.  Falls back to a plain heap allocation at
       runtime whenever no arena scope is open at the call site.  A unit of
       non-atomic pointers has its pointer's factory instead, chosen at the
       seam ({!Cpp_passes.Erasure.lower_pointer_slots}). *)
    ( if Base.Probe.checking () then
        if Unit_plan.Context.non_atomic_rc ctx.unit then
          CErrors.anomaly (Pp.str "pp_cpp_expr: an arena allocation of a non-atomic pointer reached the printer") );
    let inner = pp_cpp_type ctx false [] t in
    if Base.Table.std_lib () = "BDE" then
      (* No runtime arena under BDE (arena.h is std-only): plain factory. *)
      cpp_angle (sn ctx.unit).make_shared inner
    else begin
      writes Base.Table.arena_header;
      cpp_angle Cpp_ir.Crane_rt.arena_make_shared inner
    end
  | Aggregate {struct_ = id; type_args = tys; values = es} ->
    let es_s = pp_list (pp_delimited ctx env args) es in
    let templates =
      match tys with
      | [] -> mt ()
      | _ -> str "<" ++ pp_list (pp_cpp_type ctx false []) tys ++ str ">"
    in
    let struct_name = Unit_plan.Cpp_names.built_struct ctx id in
    typename_prefix_for ctx struct_name
    ++ Base.Cpp_name.pp struct_name ++ templates ++ str "{" ++ es_s ++ str "}"
  | Local_aggregate {struct_ = id; type_args = tys; values = es} ->
    let es_s = pp_list (pp_delimited ctx env args) es in
    let templates =
      match tys with
      | [] -> mt ()
      | _ -> str "<" ++ pp_list (pp_cpp_type ctx false []) tys ++ str ">"
    in
    Id.print id ++ templates ++ str "{" ++ es_s ++ str "}"
  | Member (e, id) ->
    ( match e with
    | Dereference This -> str "this->" ++ Id.print id
    | _ when Option.has_some (dereferenced e) ->
      pp_object ctx env args (Option.get (dereferenced e)) ++ str "->" ++ Id.print id
    | Dereference _ | Foreign_text _ ->
      str "(" ++ pp_cpp_expr ctx env args e ++ str ")." ++ Id.print id
    | e when foreign_prefix_operator e ->
      str "(" ++ pp_cpp_expr ctx env args e ++ str ")." ++ Id.print id
    | _ -> pp_cpp_expr ctx env args e ++ str "." ++ Id.print id )
  | Project (e, id, _) -> pp_member_of ctx env args e (str (short_name ctx Type id))
  | Literal (String s) ->
    let text = Pstring.to_string s in
    let quoted = str (I.String_literal.quote text) in
    (* A NUL ends a character array read as a string: the string is
       constructed from the array and its length. *)
    if String.contains text '\000' then (
      writes_standard "string";
      str (sn ctx.unit).string ++ str "(" ++ quoted ++ str (", " ^ string_of_int (String.length text) ^ ")") )
    else quoted
  | Literal (Characters s) -> str (I.String_literal.quote (Pstring.to_string s))
  (* An array literal outside its type's constructor, at an array type
     nothing maps: the braced list of its elements. *)
  | Persistent_array (elems, _) ->
    str "{" ++ pp_list (pp_delimited ctx env args) (Array.to_list elems) ++ str "}"
  | Literal (Uint63 x) ->
    (* Spelled through the mapping of the primitive type. *)
    let s = Uint63.to_string x in
    let mapped = Option.bind (uint63_type ()) (Unit_plan.Cpp_names.inline_custom_text ctx) in
    ( match mapped with
    | Some "int64_t" -> str ("INT64_C(" ^ s ^ ")")
    | Some cpp_type -> str (cpp_type ^ "(" ^ s ^ ")")
    | None -> str s )
  | Literal (Float f) -> str (spell_double (Float64.to_float f))
  | Concept_application (concept, subject, tys) ->
    (* A concept is hoisted out of every enclosing struct, so it is named
       unqualified here however deeply the subject is nested. *)
    pp_concept_name_of_ref ctx concept
    ++ str "<"
    ++ pp_global ctx Type subject
    ++ prlist (fun ty -> str ", " ++ pp_cpp_type ctx false [] ty) tys
    ++ str ">"
  | Requires {params = ty_vars; constraints = exprs; type_requirements = type_reqs} ->
    let ty_vars_s =
      match ty_vars with
      | [] -> mt ()
      | _ ->
        str "("
        ++ pp_list
             (fun (ty, id) -> pp_cpp_type ctx false [] ty ++ spc () ++ Id.print id)
             ty_vars
        ++ str ") "
    in
    let type_reqs_s =
      prlist_with_sep
        fnl
        (fun ty -> str "  " ++ pp_cpp_type ctx false [] ty ++ str ";")
        type_reqs
    in
    let exprs_s =
      prlist_with_sep
        fnl
        (fun (e1, e2) ->
          str "  { "
          ++ pp_cpp_expr ctx env args e1
          ++ str " } -> "
          ++ pp_cpp_expr ctx env args e2
          ++ str ";" )
        exprs
    in
    str "requires "
    ++ ty_vars_s
    ++ str "{"
    ++ fnl ()
    ++ type_reqs_s
    ++ ( if type_reqs <> [] && exprs <> [] then
           fnl ()
         else
           mt () )
    ++ exprs_s
    ++ fnl ()
    ++ str "}"
  | This -> str "this"
  | Shared_from_this ty ->
    (* [crane::rc] returns a mutable [rc<T>] from [rc_from_this()], so no
       const_pointer_cast is needed; [std::shared_ptr] needs the cast to strip
       the const that [shared_from_this()] adds in const methods. *)
    if String.equal (sn ctx.unit).shared_ptr Cpp_ir.Crane_rt.rc then
      str "this->rc_from_this()"
    else
      str "std::const_pointer_cast<"
      ++ pp_cpp_type ctx false [] ty
      ++ str ">(this->shared_from_this())"
  | Access (acc, e, id) ->
    ( match (acc, dereferenced e) with
    | Dot, Some inner ->
      (* Dot access on a dereferenced pointer is arrow access on the pointer. *)
      pp_object ctx env args inner ++ str "->" ++ Id.print id
    | _ -> pp_object ctx env args e ++ str (pp_obj_access acc) ++ Id.print id )
  | Access_call (acc, obj, method_name, call_args) ->
    ( match (acc, dereferenced obj) with
    | Dot, Some inner -> pp_object ctx env args inner ++ str "->"
    | _ -> pp_object ctx env args obj ++ str (pp_obj_access acc) )
    ++ Id.print method_name
    ++ str "(" ++ pp_list (pp_delimited ctx env args) call_args ++ str ")"
  | Scope (e, id, []) ->
    pp_cpp_expr ctx env args e ++ str "::" ++ Id.print id
  | Scope (e, id, tys) ->
    pp_cpp_expr ctx env args e ++ str "::template " ++ Id.print id ++ str "<"
    ++ pp_list (pp_cpp_type ctx false []) tys ++ str ">"
  (* A named global qualifying a member in value position was spelled as the
     value it names at the seam ({!Cpp_passes.Erasure.lower_qualifiers}): what is
     left is a type, written without [typename], since a member follows. *)
  | Type_member (Entity_application (_, _, []), _) ->
    CErrors.anomaly
      (Pp.str "pp_cpp_expr: a type qualifier in value position not lowered (Cpp_passes.Erasure.lower_qualifiers)")
  | Type_member (ty, id) ->
    pp_cpp_type ~lead:false ctx false [] ty ++ str "::" ++ Id.print id
  | Convertible_to ty ->
    writes_standard "concepts";
    str "std::convertible_to<" ++ pp_cpp_type ctx false [] ty ++ str ">"
  | Abort (msg, ty) ->
    writes_standard "stdexcept";
    str "([]() -> "
    ++ pp_cpp_type ctx false [] ty
    ++ str " { throw "
    ++ str (sn ctx.unit).logic_error
    ++ str "(\""
    ++ str (I.String_literal.escape msg)
    ++ str "\"); })()"
  | Enum_value (ind, ctor) ->
    (* [EnumType::Constructor] for an enum class value, the enum named as
       resolution qualifies it where it is written
       ({!Unit_plan.Cpp_names.enumerator_qualifier}). *)
    Base.Cpp_name.pp_qualifier (fun s -> Base.Cpp_name.Class s) (Unit_plan.Cpp_names.enumerator_qualifier ctx Enumerator_value ind)
    ++ Id.print ctor
  | Literal Null_pointer -> str "nullptr"
  | In_place ->
    writes_standard "utility";
    str ((sn ctx.unit).ns ^ "::in_place")
  | In_place_index i ->
    writes_standard "utility";
    str ((sn ctx.unit).ns ^ "::in_place_index<" ^ string_of_int i ^ ">")
  | Braced es ->
    str "{" ++ pp_list (pp_delimited ctx env args) es ++ str "}"
  | List_literal (_, f, _, es) ->
    pp_cpp_expr ctx env args f ++ str "({" ++ pp_list (pp_delimited ctx env args) es ++ str "})"
  | Variant_get (ty, None) ->
    writes_variant ctx;
    str ((sn ctx.unit).get ^ "<") ++ pp_cpp_type ctx false [] ty ++ str ">"
  | Variant_get (ty, Some e) ->
    writes_variant ctx;
    str ((sn ctx.unit).get ^ "<") ++ pp_cpp_type ctx false [] ty ++ str ">("
    ++ pp_cpp_expr ctx env args e
    ++ str ")"
  | Holds_alternative ty ->
    writes_variant ctx;
    str ((sn ctx.unit).holds_alternative ^ "<") ++ pp_cpp_type ctx false [] ty ++ str ">"
  | Declval ty ->
    writes_standard "utility";
    str "std::declval<" ++ pp_cpp_type ctx false [] ty ++ str ">()"
  | Type_tag ty ->
    writes_standard "type_traits";
    str "std::type_identity<" ++ pp_cpp_type ctx false [] ty ++ str ">{}"
  | Baked_value (ty, image) ->
    str "crane::bake::read<" ++ pp_cpp_type ctx false [] ty ++ str ">(" ++ str image ++ str ")"
  | Type_name ty -> pp_cpp_type ctx false [] ty
  (* A helper of Crane's runtime, named after the header declaring it is
     noted as needed. *)
  | Runtime h ->
    (match h with
     | Cpp_ir.Crane_rt.Raw | Cpp_ir.Crane_rt.Deep_box | Cpp_ir.Crane_rt.Share_shared_child ->
       writes Base.Table.erase_fn_header
     | Cpp_ir.Crane_rt.Unbox_field -> writes (Base.Table.Runtime Cpp_ir.Crane_rt.field_header)
     | Cpp_ir.Crane_rt.Apply2 | Cpp_ir.Crane_rt.Bind_front | Cpp_ir.Crane_rt.Compact_closure -> writes (Base.Table.Runtime Cpp_ir.Crane_rt.fn_header)
     | Cpp_ir.Crane_rt.Constant _ | Cpp_ir.Crane_rt.Immortal ->
       writes (Base.Table.Runtime Cpp_ir.Crane_rt.shared_block_header)
     | Cpp_ir.Crane_rt.Writable -> writes (Base.Table.Runtime Cpp_ir.Crane_rt.obj_header)
     | Cpp_ir.Crane_rt.Make_rc_reusing_unchecked | Cpp_ir.Crane_rt.Reuse_step
     | Cpp_ir.Crane_rt.Share_child -> ());
    str (Cpp_ir.Crane_rt.name h)
  | Numeral (r, n) ->
    Base.Common.writes_custom r;
    str n.text
  | Foreign_text code -> str code
  | Binary (op, lhs, rhs) ->
    (* Parenthesize && subexpressions inside || to avoid
       -Wlogical-op-parentheses warnings.  A structured operator's operand
       is parenthesised by precedence, and so is any binary operand of a
       bitwise or shift operator, which clang warns about otherwise. *)
    let p = I.Binary_operator.precedence op in
    let parenthesised child = str "(" ++ pp_cpp_expr ctx env args child ++ str ")" in
    let paren_child ~right (child : expr) =
      let q = expr_precedence child in
      match (match child with Mapped_operation (_, c) -> c | c -> c) with
      | Binary (And, _, _) when op = Or -> parenthesised child
      | Binary (Or, _, _) when op = And -> parenthesised child
      | Binary (op', _, _) when structured_binop op' && q < p -> parenthesised child
      | Binary _ when q < p || (right && q = p && op <> And && op <> Or) -> parenthesised child
      | _ when not (structured_binop op) -> pp_cpp_expr ctx env args child
      | _ when q < p || (right && q = p) -> parenthesised child
      | Binary (op', _, _)
        when op' <> op
             && (match op with Bit_and | Bit_or | Bit_xor | Shift_left | Shift_right -> true | _ -> false) ->
        parenthesised child
      | Binary ((Bit_and | Bit_or | Bit_xor | Shift_left | Shift_right), _, _) when q > p -> parenthesised child
      | _ -> pp_cpp_expr ctx env args child
    in
    paren_child ~right:false lhs
    ++ str " "
    ++ str (I.Binary_operator.spelling op)
    ++ str " "
    ++ paren_child ~right:true rhs
  | Conditional (cond, then_expr, else_expr) ->
    (* Wrap the whole ternary in parentheses, so a conditional used as a
       subexpression cannot bind incorrectly against a surrounding operator. *)
    str "("
    ++ pp_cpp_expr ctx env args cond
    ++ str " ? "
    ++ pp_cpp_expr ctx env args then_expr
    ++ str " : "
    ++ pp_cpp_expr ctx env args else_expr
    ++ str ")"
  | Literal (Bool b) -> str (if b then "true" else "false")
  | Literal (Int n) -> str (string_of_int n)
  | Unary (op, e) ->
    (* Parenthesize the operand only when it is a lower-precedence compound
       expression (a binary operator or ternary), so that e.g. [!(a == b)] is
       not emitted as the mis-parsed [!a == b]. Leaf operands like [&x] / [!flag]
       stay unparenthesized. *)
    let operand =
      match e with
      | Binary _ | Conditional _ -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
      | _ when expr_precedence e < 15 -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
      (* [- -x], never the decrement [--x]. *)
      | _ when op = Negate && expr_precedence e = 15 -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
      | _ -> pp_cpp_expr ctx env args e
    in
    str (spell_unop op) ++ operand
  | Literal (Integer (t, v)) -> str (I.Integer_type.spell_literal t v)
  | Integer_conversion (k, ty, e) ->
    if k = Saturate then writes (Base.Table.Runtime Cpp_ir.Crane_rt.saturating_header);
    str (I.Integer_conversion.cast k) ++ str "<" ++ pp_cpp_type ctx false [] ty ++ str ">("
    ++ pp_delimited ctx env args e ++ str ")"
  | Index (a, i) -> pp_object ctx env args a ++ str "[" ++ pp_delimited ctx env args i ++ str "]"
  | Named_call (f, tys, es) ->
    Option.iter (fun h -> writes (Base.Table.Runtime h)) (Cpp_ir.Crane_rt.header_of_name f);
    let templates =
      match tys with [] -> mt () | _ -> str "<" ++ pp_list (pp_cpp_type ctx false []) tys ++ str ">"
    in
    str f ++ templates ++ str "(" ++ pp_list (pp_delimited ctx env args) es ++ str ")"
  | Mapped_operation (r, e) ->
    Base.Common.writes_custom r;
    pp_cpp_expr ctx env args e
  | Unbox (To ty, e) ->
    writes_obj ();
    str Cpp_ir.Crane_rt.obj_cast ++ str "<" ++ pp_cpp_type ctx false [] ty ++ str ">("
    ++ pp_cpp_expr ctx env args e ++ str ")"
  | Unbox (Or_keep ty, e) ->
    writes_standard "type_traits";
    let ty_pp = pp_cpp_type ctx false [] ty and e_pp = pp_cpp_expr ctx env args e in
    str "[&]() -> " ++ ty_pp
    ++ str " { if constexpr (std::is_same_v<" ++ ty_pp
    ++ str (", " ^ Cpp_ir.Crane_rt.obj ^ ">) return ") ++ e_pp
    ++ str "; else return " ++ str Cpp_ir.Crane_rt.obj_cast
    ++ str "<" ++ ty_pp ++ str ">(" ++ e_pp ++ str "); }()"
  | Unbox (List (list_ty, flat_ty), e) ->
    pp_cpp_type ctx false [] list_ty
    ++ str "(" ++ str Cpp_ir.Crane_rt.obj_cast ++ str "<"
    ++ pp_cpp_type ctx false [] flat_ty
    ++ str ">(" ++ pp_cpp_expr ctx env args e ++ str "))"
  | Any_cast (ty, e) | Tolerant_any_cast (ty, e) ->
    writes_obj ();
    (* A binder holding a known type in a box is read bare inside a cast
       that already names its type; {!Cpp_passes.Erasure.lower_boxed_reads} leaves
       it so. *)
    let inner = pp_cpp_expr ctx env args e in
    (* Which caster, and whether the cast is needed at all, was decided by
       {!Cpp_passes.Erasure.resolve_casts}. *)
    let caster =
      match t with
      | Tolerant_any_cast _ ->
        writes Base.Table.erase_fn_header;
        Cpp_ir.Crane_rt.any_cast
      | _ -> Cpp_ir.Crane_rt.obj_cast
    in
    str caster ++ str "<" ++ pp_cpp_type ctx false [] ty ++ str ">(" ++ inner
    ++ str ")"
  | Erase_callable
      (shape, (Entity (GlobRef.ConstRef _, [], (None | Some {inline = None; _})) as g)) ->
    (* A global never changes, so neither does its adapter: made once.  A
       method is never a global here: it is named through a lambda
       ({!Cpp_ir.Expr.Method_value}), never as itself. *)
    writes Base.Table.erase_fn_header;
    str Cpp_ir.Crane_rt.erase_global ++ str "<" ++ pp_cpp_expr ctx env args g
    ++ ( match shape with
       | Boxed_whole -> mt ()
       | At_signature ty -> str ", " ++ pp_cpp_type ctx false [] ty )
    ++ str ">()"
  | Erase_callable (shape, e) ->
    writes Base.Table.erase_fn_header;
    str Cpp_ir.Crane_rt.erase_fn
    ++ ( match shape with
       | Boxed_whole -> mt ()
       | At_signature ty -> str "<" ++ pp_cpp_type ctx false [] ty ++ str ">" )
    ++ str "("
    ++ pp_cpp_expr ctx env args e
    ++ str ")"
  | Erased_call (f, a) ->
    (* The one signature a callable is erased into storage at, so the one it
       can be recovered at; each application yields a [std::any] in turn. *)
    writes_obj ();
    writes_standard "functional";
    str Cpp_ir.Crane_rt.obj_cast
    ++ str "<"
    ++ pp_cpp_type ctx false [] (Function ([Any], Any))
    ++ str ">("
    ++ pp_cpp_expr ctx env args f
    ++ str ")("
    ++ pp_cpp_expr ctx env args a
    ++ str ")"
  | Tolerant_call (f, call_args) ->
    writes Base.Table.erase_fn_header;
    str Cpp_ir.Crane_rt.call_erased
    ++ str "("
    ++ prlist_with_sep pr_comma (pp_cpp_expr ctx env args) (f :: call_args)
    ++ str ")"
  | Function_value e ->
    writes (Base.Table.Runtime Cpp_ir.Crane_rt.fn_header);
    str Cpp_ir.Crane_rt.fn ++ str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | Convert (ty, e) ->
    writes Base.Table.erase_fn_header;
    str Cpp_ir.Crane_rt.convert
    ++ str "<"
    ++ pp_cpp_type ctx false [] ty
    ++ str ">("
    ++ pp_cpp_expr ctx env args e
    ++ str ")"
  (* Whether the target boxes its elements was decided at the seam
     ({!Cpp_passes.Erasure.instantiate_foreign}). *)
  | Container_cast (ty, e, _) ->
    writes Base.Table.erase_fn_header;
    str Cpp_ir.Crane_rt.container_cast ++ str "<"
    ++ pp_cpp_type ctx false [] ty
    ++ str ">("
    ++ pp_cpp_expr ctx env args e
    ++ str ")"
  | Variant_get_if (ty, e) ->
    writes_variant ctx;
    str ((sn ctx.unit).get_if ^ "<") ++ pp_cpp_type ctx false [] ty ++ str ">("
    ++ pp_cpp_expr ctx env args e ++ str ")"

(** [pp_object ctx env args e] prints [e] in the position a [.], [->] or member
    call is about to be applied to.

    Postfix operators bind tighter than the prefix ones, so an [e] that prints
    with a leading [*] has to be parenthesised for the access to apply to [e]
    as a whole rather than to its operand. *)
(* A constructor's arguments. An array literal alone among them is the
   element list and the default, [T({elems}, def)]. *)
and pp_construct_args ctx env args (ts : expr list) =
  match ts with
  | [Persistent_array (elems, def)] ->
    str "{" ++ pp_list (pp_delimited ctx env args) (Array.to_list elems) ++ str "}, "
    ++ pp_delimited ctx env args def
  | _ -> pp_list (pp_delimited ctx env args) ts

(* [e] where the text around it delimits a whole expression: an argument,
   an initialiser, the right of an assignment, a returned value.  A
   conditional, which parenthesises itself everywhere else, and a mapping's
   text that parenthesises itself whole are written bare. *)
and pp_delimited ctx env args (e : expr) =
  match e with
  | Conditional (c, a, b) | Mapped_operation (_, Conditional (c, a, b)) ->
    pp_cpp_expr ctx env args c ++ str " ? " ++ pp_cpp_expr ctx env args a ++ str " : " ++ pp_cpp_expr ctx env args b
  | Foreign ((Constant | Call), fr) -> (
    match I.Foreign.unparenthesised fr.pieces with
    | Some pieces -> pp_foreign ctx env [] ~delimited:true {fr with pieces}
    | None -> pp_foreign ctx env [] ~delimited:true fr )
  | _ -> pp_cpp_expr ctx env args e

(* [e] where the text around it delimits it but a conditional keeps its
   parentheses, as everywhere but {!pp_delimited}: a statement, an [if]'s
   condition.  A mapping's text there is printed knowing it is whole. *)
and pp_whole ctx env args (e : expr) =
  match e with
  | Foreign ((Constant | Call), fr) -> pp_foreign ctx env [] ~delimited:true fr
  | Mapped_operation (r, Foreign ((Constant | Call), fr)) ->
    Base.Common.writes_custom r;
    pp_foreign ctx env [] ~delimited:true fr
  | _ -> pp_cpp_expr ctx env args e

(** The member [field] of [e]: of a pointer it dereferences, with [->]; of
    a prefix operator's result, parenthesised ([*_cs.f] reads [f] of [_cs]). *)
and pp_member_of ctx env args (e : expr) field =
  match e with
  | Dereference This -> str "this->" ++ field
  | _ when Option.has_some (dereferenced e) ->
    pp_object ctx env args (Option.get (dereferenced e)) ++ str "->" ++ field
  | Dereference _ | Foreign_text _ -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")." ++ field
  | e when foreign_prefix_operator e -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")." ++ field
  | _ -> pp_cpp_expr ctx env args e ++ str "." ++ field

and pp_object ctx env args (e : expr) =
  match e with
  | Dereference _ -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | Literal (Int _ | Integer _) -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | (Binary _ | Unary _ | Mapped_operation _) when expr_precedence e < 16 ->
    str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | Foreign_text s when String.length s > 0 && s.[0] = '*' ->
    str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | e when foreign_prefix_operator e -> str "(" ++ pp_cpp_expr ctx env args e ++ str ")"
  | _ -> pp_cpp_expr ctx env args e

(** Pretty-print a statement as C++ source.

    @param env   name environment (see {!pp_cpp_expr})
    @param args  accumulated argument list forwarded to sub-expression printers *)
and pp_cpp_stmt ctx env args (stmt : stmt) =
  (* Whether [e] is written [U(y)] or [U()], which C++ reads as a parameter's
     declaration where one may stand. *)
  let rec reads_as_parameter (e : expr) =
    match e with
    | Mapped_operation (_, e) -> reads_as_parameter e
    | Converting_construct (_, ([] | [Local _])) | Foreign (Call, {values = [Local _]; _}) -> true
    | _ -> false
  in
  match stmt with
  | Return None -> str "return;"
  | Return (Some (Abort (msg, _))) ->
    writes_standard "stdexcept";
    str "throw "
    ++ str (sn ctx.unit).logic_error
    ++ str "(\""
    ++ str (I.String_literal.escape msg)
    ++ str "\");"
  | Return (Some e) ->
    str "return " ++ pp_delimited ctx env args e ++ str ";"
  | Declare (id, ty, _) ->
    pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id ++ str ";"
  (* The block assigns the variable declared in front of it. *)
  | Bind_variable (id, Declare (ty, _), Foreign (Statements, fr)) ->
    let decl = pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id ++ str ";" in
    prlist_with_sep fnl (fun x -> x)
      (decl :: List.map str (pp_block_statements ctx env fr ~result:(Pp.string_of_ppcmds (Id.print id))))
  (* [T x = T(args);] is written [T x(args);], the same initialisation;
     with no argument it would declare a function. *)
  | Bind_variable
      (id, Declare (ty, _), (Converting_construct (ty', (_ :: _ as ts)) | Mapped_operation (_, Converting_construct (ty', (_ :: _ as ts)))))
    when Pp.string_of_ppcmds (pp_cpp_type ctx false [] ty) = Pp.string_of_ppcmds (pp_cpp_type ctx false [] ty') ->
    (* [T x(U(y));] declares a function taking a [U], unless its first
       argument is parenthesised. *)
    let ts =
      match ts with
      | t :: rest when List.for_all reads_as_parameter ts ->
        let one t = pp_construct_args ctx env args [t] in
        str "(" ++ one t ++ str ")" ++ prlist (fun t -> str ", " ++ one t) rest
      | _ -> pp_construct_args ctx env args ts
    in
    pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id ++ str "(" ++ ts ++ str ");"
  | Bind_variable (id, Declare (ty, _), e) ->
    pp_cpp_type ctx false [] ty
    ++ str " "
    ++ Id.print id
    ++ str " = "
    ++ pp_delimited ctx env args e
    ++ str ";"
  | Bind_variable (id, Existing, e) ->
    Id.print id ++ str " = " ++ pp_delimited ctx env args e ++ str ";"
  | Bind_variable (id, Declare_static ty, e) ->
    str "static " ++ pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id ++ str " = "
    ++ pp_cpp_expr ctx env args e ++ str ";"
  | Expression e -> pp_whole ctx env args e ++ str ";"
  | Throw_value e -> str "throw " ++ pp_delimited ctx env args e ++ str ";"
  | Throw msg ->
    writes_standard "stdexcept";
    str "throw "
    ++ str (sn ctx.unit).logic_error
    ++ str "(\""
    ++ str (I.String_literal.escape msg)
    ++ str "\");"
  | Switch {scrutinee = scrut; enum = ind; branches; default} ->
    (* A switch over an enum class, each case label qualified with the enum
       as resolution names it at a case label
       ({!Unit_plan.Cpp_names.enumerator_qualifier}). *)
    let type_name = Base.Cpp_name.pp (Unit_plan.Cpp_names.enumerator_qualifier ctx Case_label ind) in
    let ends_with_return (stmts : stmt list) =
      match List.rev stmts with
      | Return _ :: _ -> true
      | _ -> false
    in
    let pp_branch (ctor, stmts) =
      str "case "
      ++ type_name
      ++ str "::"
      ++ Id.print ctor
      ++ str ": {"
      ++ fnl ()
      ++ pp_list_stmt (pp_cpp_stmt ctx env args) stmts
      ++ ( if ends_with_return stmts then mt ()
         else fnl () ++ str "break;" )
      ++ fnl ()
      ++ str "}"
    in
    writes_standard "utility";
    str "switch ("
    ++ pp_cpp_expr ctx env args scrut
    ++ str ") {"
    ++ fnl ()
    ++ prlist_with_sep fnl pp_branch branches
    ++ fnl ()
    ++ ( match default with
       | Some stmts ->
         str "default: {"
         ++ fnl ()
         ++ pp_list_stmt (pp_cpp_stmt ctx env args) stmts
         ++ fnl ()
         ++ str "}"
       | None ->
         str "default:"
         ++ fnl ()
         ++ str ("  " ^ (sn ctx.unit).unreachable ^ "();") )
    ++ fnl ()
    ++ str "}"
  | Assert precond ->
    (* The Rocq term is pretty-printed and may span several lines; a bare [//]
       would only comment out the first one and leave the rest to be parsed as
       C++.  Prefix every line. *)
    let statement = match precond with Checked s | Stated s -> s in
    let lines = String.split_on_char '\n' statement in
    let lines = List.map (fun l -> String.trim l) lines in
    let lines = List.filter (fun l -> l <> "") lines in
    prlist_with_sep fnl
      (fun l -> str "// " ++ str l)
      ( match lines with
      | [] -> ["Precondition:"]
      | first :: rest -> ("Precondition: " ^ first) :: rest )
    ++
    ( match precond with
    | Checked expr_str ->
      writes_standard "cassert";
      fnl () ++ str "assert(" ++ str expr_str ++ str ");"
    | Stated _ -> mt () )
  (* A compile-time branch on whether one type converts to another
     ({!Cpp_ir.Crane_rt.convertible}). *)
  | If_constexpr {test = Convertible (t1, t2); then_ = then_stmts; else_ = else_stmts} ->
    writes Base.Table.erase_fn_header;
    str "if constexpr (" ++ str Cpp_ir.Crane_rt.convertible ++ str "<"
    ++ pp_cpp_type ctx false [] t1
    ++ str ", "
    ++ pp_cpp_type ctx false [] t2
    ++ str ">) {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) then_stmts
    ++ fnl ()
    ++ str "} else {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) else_stmts
    ++ fnl ()
    ++ str "}"
  | If {condition = cond; then_ = then_stmts; else_ = else_stmts} ->
    str "if ("
    ++ pp_whole ctx env args cond
    ++ str ") {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) then_stmts
    ++ fnl ()
    ++ ( match else_stmts with
       | [] -> str "}"
       | [(If _ as inner)] ->
         (* an else branch that is one conditional continues the chain *)
         str "} else " ++ pp_cpp_stmt ctx env args inner
       | _ ->
         str "} else {"
         ++ fnl ()
         ++ pp_list_stmt (pp_cpp_stmt ctx env args) else_stmts
         ++ fnl ()
         ++ str "}" )
  | If_declaration {name = id; type_ = ty; init; then_ = then_stmts; else_ = else_stmts} ->
    str "if ("
    ++ pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id
    ++ str " = " ++ pp_cpp_expr ctx env args init
    ++ str ") {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) then_stmts
    ++ fnl ()
    ++ (match else_stmts with
        | [] -> str "}"
        | _ ->
          str "} else {"
          ++ fnl ()
          ++ pp_list_stmt (pp_cpp_stmt ctx env args) else_stmts
          ++ fnl ()
          ++ str "}")
  | Foreign_text code ->
    if Base.Common.contains_substring code "std::vector" then
      writes_standard "vector";
    str code
  | Comment text ->
    str ("// " ^ text)
  | Local_struct (name, fields) ->
    str "struct "
    ++ Id.print name
    ++ str " { "
    ++ prlist_with_sep mt
         (fun (fid, ty) ->
           pp_cpp_type ctx false [] ty ++ str " " ++ Id.print fid ++ str "; ")
         fields
    ++ str "};"
  | Local_type_alias (name, ty) ->
    str "using " ++ Id.print name ++ str " = " ++ pp_cpp_type ctx false [] ty ++ str ";"
  | Declare_value_initialized (id, ty) ->
    pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id ++ str "{};"
  | Structured_binding (u, ids, e) ->
    str (match u with Borrowed -> "const auto& [" | Owned _ -> "auto [") ++ prlist_with_sep (fun () -> str ", ") Id.print ids
    ++ str "] = " ++ pp_cpp_expr ctx env args e ++ str ";"
  | For_range (id, e, body) ->
    str "for (auto& " ++ Id.print id ++ str " : "
    ++ pp_cpp_expr ctx env args e
    ++ str ") {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) body
    ++ fnl ()
    ++ str "}"
  | While_declaration {name = id; type_ = ty; init; body} ->
    str "while ("
    ++ pp_cpp_type ctx false [] ty ++ str " " ++ Id.print id
    ++ str " = " ++ pp_cpp_expr ctx env args init
    ++ str ") {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) body
    ++ fnl ()
    ++ str "}"
  | While (cond, body) ->
    str "while ("
    ++ pp_cpp_expr ctx env args cond
    ++ str ") {"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) body
    ++ fnl ()
    ++ str "}"
  | Block stmts ->
    str "{"
    ++ fnl ()
    ++ pp_list_stmt (pp_cpp_stmt ctx env args) stmts
    ++ fnl ()
    ++ str "}"
  | Continue -> str "continue;"
  | Break -> str "break;"
  | Assign (lhs, e) ->
    pp_cpp_expr ctx env args lhs
    ++ str " = "
    ++ pp_delimited ctx env args e
    ++ str ";"
  | Custom_match
    ({return_type = typ; scrutinee = t; type_args = tyargs; branches = cases; pieces = Instantiated pieces; _} as
      cmatch) ->
    (* Scrutinee caching (auto _cs = expr;) is handled during translation
       in [Core_to_cpp.Match.gen_custom_cpp_case], which prepends a declaration before this node
       when the template uses %scrut more than once with a non-trivial
       scrutinee.  The printer writes the pieces. *)
    Base.Common.writes_custom cmatch.inductive;
    let unbound what =
      CErrors.anomaly
        Pp.(str ("Custom syntax: unbound " ^ what ^ " in the match of ") ++ GlobRef.print cmatch.inductive) in
    let branch i = match List.nth_opt cases i with Some b -> b | None -> unbound "branch" in
    let binder i j = match List.nth_opt (branch i).params j with Some p -> p | None -> unbound "binder" in
    let piece : I.Stmt.Custom_match.piece -> _ = function
      | Text s -> str s
      | Scrutinee {parenthesised} ->
        let printed = pp_cpp_expr ctx env [] t in
        ( match t with
        | Literal (String s) -> string_object ctx s printed
        (* A scrutinee carrying a prefix pointer operator binds looser than
           whatever the template appends: the option template's
           [%scrut.has_value()] applied to a recursive occurrence stored
           behind a smart pointer, written [*a1], came out as
           [*a1.has_value()].  Only the pointer operators need this: they are
           the ones a template can follow with a member access; the logical
           and arithmetic prefixes already bind tighter than anything a
           template appends. *)
        | _ ->
          check_leading_pointer_operator t printed;
          if parenthesised then surround printed else printed )
      | Matched_type -> pp_cpp_type ctx false [] typ
      | Type_argument i -> (
        (* Every type argument the text names was supplied at the seam
           ({!Cpp_passes.Erasure.supply_template_args}). *)
        match List.nth_opt tyargs i with Some ty -> pp_cpp_type ctx false [] ty | None -> unbound "type argument" )
      | Branch i ->
        pp_list_stmt (pp_cpp_stmt ctx env []) (branch i).body
      | Binder (i, j) ->
        let p = binder i j in
        if p.used || not (sn ctx.unit).placeholder then Id.print p.name else str "_"
      (* Spellable: one that is not was materialised at the seam
         ({!Cpp_passes.Erasure.materialise}). *)
      | Binder_type (i, j) -> pp_cpp_type ctx false [] (binder i j).type_
    in
    List.fold_left (fun acc p -> acc ++ piece p) (mt ()) pieces
  | Match (scrut, branches, default) ->
    writes_variant ctx;
    (* Print an if/else-if chain using [std::holds_alternative] for
       discrimination, then structured bindings via [std::get]:

         if (std::holds_alternative<Ctor>(_sv->v())) {
           const auto& [d_f0, d_f1] = std::get<Ctor>(_sv->v());
           body
         }

       Structured bindings ([field_bindings] non-empty) decompose the
       constructor struct into individual field variables.  The binding
       names come from the Rocq constructor field names (with numeric
       suffixes for nested matches to avoid shadowing).

       Frame-dispatch branches ([field_bindings] empty, [var = Some _f])
       use a single aggregate binding:
         [const auto& _f = std::get<FrameType>(_fsv);]

       Branches without a binding ([var = None]) emit no binding.

       A computed scrutinee was declared, named, in front of the match at
       the seam ({!Cpp_passes.Erasure.name_scrutinees}): what is read here is a
       local or the receiver.

       The last explicit branch before [None] default (= exhaustive match
       without wildcard) uses plain [else] — the discriminant check is
       redundant since Rocq guarantees exhaustiveness.

       Single-constructor exhaustive matches (one branch, no wildcard)
       emit just the binding + body inline — no if/else needed. *)
    let n_branches = List.length branches in
    (* Helper: [std::holds_alternative<Ctor>(scrut)]. *)
    let pp_holds scrut_var_pp (br : _ I.Stmt.Match.branch) =
      str (sn ctx.unit).holds_alternative ++ str "<"
      ++ pp_cpp_type ctx false [] br.ctor_type ++ str ">("
      ++ Lazy.force scrut_var_pp ++ str ")"
    in
    (* Helper: binding statement inside the if-block.
       - Structured bindings: [const auto& [f1, f2] = std::get<T>(scrut);]
       - Frame dispatch (no field bindings): [const auto& _f = std::get<T>(scrut);]
       - No binding: empty. *)
    let pp_block_binding scrut_var_pp (br : _ I.Stmt.Match.branch) =
      match br.field_bindings with
      | _ :: _ ->
        let binding_qual =
          if scrut.owned then "auto& [" else "const auto& ["
        in
        let pp_field_binding (fb : _ I.Stmt.Match.field_binding) =
          if fb.used || not (sn ctx.unit).placeholder then Id.print fb.name else str "_"
        in
        if scrut.flat then
          str binding_qual
          ++ prlist_with_sep (fun () -> str ", ")
               pp_field_binding
               br.field_bindings
          ++ str "] = " ++ Lazy.force scrut_var_pp ++ str ";"
        else
          str binding_qual
          ++ prlist_with_sep (fun () -> str ", ")
               pp_field_binding
               br.field_bindings
          ++ str "] = " ++ str (sn ctx.unit).get ++ str "<"
          ++ pp_cpp_type ctx false [] br.ctor_type ++ str ">("
          ++ Lazy.force scrut_var_pp ++ str ");"
      | [] ->
        ( match br.var with
        | Some var_id ->
          if scrut.owned then begin
            writes_standard "utility";
            str "auto " ++ Id.print var_id
            ++ str " = std::move(" ++ str (sn ctx.unit).get ++ str "<"
            ++ pp_cpp_type ctx false [] br.ctor_type ++ str ">("
            ++ Lazy.force scrut_var_pp ++ str "));"
          end
          else
            str "const auto& " ++ Id.print var_id
            ++ str " = " ++ str (sn ctx.unit).get ++ str "<"
            ++ pp_cpp_type ctx false [] br.ctor_type ++ str ">("
            ++ Lazy.force scrut_var_pp ++ str ");"
        | None -> mt () )
    in
    (* The scrutinee object under the variant accessor: pointer
       [Access_call (Arrow, obj, "v", [])] ([obj->v()]) or value
       [Call (_, Access (Dot, obj, "v"), [])] ([obj.v()]). *)
    let first_scrut = scrut.expr in
    let is_value_type = scrut.access = Dot in
    let scrut_obj_opt =
      match first_scrut with
      | Access_call (Arrow, obj, v_id, []) when Id.to_string v_id = "v" ->
        Some obj
      | Call (_, Access (Dot, obj, v_id), [])
        when Id.to_string v_id = "v" ->
        Some obj
      | _ -> None
    in
    let is_receiver_obj : expr -> bool = function
      | This | Dereference This -> true
      | _ -> false
    in
    let is_owned =
      scrut.owned
      &&
      match scrut_obj_opt with
      | Some obj -> not (is_receiver_obj obj)
      | None -> true
    in
    let v_access name =
      if is_value_type then
        name ^ (if is_owned then ".v_mut()" else ".v()")
      else
        name ^ (if is_owned then "->v_mut()" else "->v()")
    in
    let unnamed () =
      CErrors.anomaly (Pp.str "pp_cpp_stmt: a match reads a scrutinee no local holds (Cpp_passes.Erasure.name_scrutinees)")
    in
    (* Forced only where it is written: a match that binds nothing and tests
       nothing writes no scrutinee. *)
    let scrut_var_pp =
      lazy
      ( match scrut_obj_opt with
      | Some (Local id) -> str (v_access (Id.to_string id))
      | Some This | Some (Dereference This) -> str (if is_owned then "this->v_mut()" else "this->v()")
      | Some _ -> unnamed ()
      | None -> (
        match first_scrut with
        | Local id -> str (Id.to_string id)
        | Dereference This -> str "*this"
        | Dereference (Local id) -> str ("*" ^ Id.to_string id)
        | _ -> unnamed () ) )
    in
    if n_branches = 1 && default = None then
      (* Single-constructor exhaustive match: emit binding + body inline.
         No if/else needed. *)
      let br = match branches with br :: _ -> br
        | [] -> CErrors.anomaly (Pp.str "pp_cpp_stmt ctx Smatch: empty branch list") in
      let binding = pp_block_binding scrut_var_pp br in
      let body_pp = pp_list_stmt (pp_cpp_stmt ctx env args) br.body in
      if binding = mt () then body_pp
      else binding ++ fnl () ++ body_pp
    else
    let pp_branch i (br : _ I.Stmt.Match.branch) =
      let keyword = if i = 0 then "if" else "} else if" in
      let is_last_no_wild =
        i = n_branches - 1 && default = None && n_branches > 1
      in
      let binding = pp_block_binding scrut_var_pp br in
      let normal_body_pp = pp_list_stmt (pp_cpp_stmt ctx env args) br.body in
      let body_pp =
        ( if binding = mt () then mt ()
          else binding ++ fnl () )
        ++ normal_body_pp
      in
      if is_last_no_wild then
        str "} else {" ++ fnl () ++ body_pp
      else
        let holds_pp = pp_holds scrut_var_pp br in
        let cond_pp =
          match br.extra_conditions with
          | [] -> holds_pp
          | conds ->
            let conds_pp =
              prlist_with_sep
                (fun () -> str " && ")
                (pp_cpp_expr ctx env args)
                conds
            in
            holds_pp ++ str " && " ++ conds_pp
        in
        str keyword ++ str " (" ++ cond_pp ++ str ") {"
        ++ fnl () ++ body_pp
    in
    let branches_pp =
      prlist_with_sep fnl (fun (i, br) -> pp_branch i br)
           (List.mapi (fun i br -> (i, br)) branches)
    in
    let default_pp =
      match default with
      | Some [] -> mt ()
      | Some stmts ->
        fnl () ++ str "} else {"
        ++ fnl () ++ pp_list_stmt (pp_cpp_stmt ctx env args) stmts
      | None when branches = [] ->
        str ((sn ctx.unit).unreachable ^ "();")
      | None ->
        mt ()
    in
    branches_pp ++ default_pp ++ fnl () ++ str "}"

(* A string literal spliced into a mapping's C++ template, as the string object
   the template's operations expect ([std::string("(") + p(a)]).  Spelled as a
   construction rather than with the [s] literal suffix, which would need a
   [using namespace] in every header that splices one. *)
and string_object ctx (s : Pstring.t) printed =
  (* One holding a NUL is printed as a string object already. *)
  if String.contains (Pstring.to_string s) '\000' then printed
  else (
    writes_standard "string";
    str (sn ctx.unit).string ++ str "(" ++ printed ++ str ")" )

(* A block's statements, each written on its own with the semicolon that
   ends it, its [%result] spelled [result]. *)
and pp_block_statements ctx env (fr : foreign) ~result =
  let rec split current : I.Foreign.piece list -> _ = function
    | [] -> if current = [] then [] else [List.rev current]
    | Statement_end :: rest -> List.rev current :: split [] rest
    | p :: rest -> split (p :: current) rest
  in
  List.map
    (fun pieces ->
      String.trim (Pp.string_of_ppcmds (pp_foreign ctx env [] ~delimited:true ~result {fr with pieces})) ^ ";")
    (split [] fr.pieces)

(* A value argument spliced into a mapping's text: a string literal as the
   [std::string] it stands for. *)
and pp_spliced ctx env ?(delimited = false) ~followed_by_dot ~followed_by_subscript (arg_expr : expr) =
  let arg = if delimited then pp_delimited ctx env [] arg_expr else pp_cpp_expr ctx env [] arg_expr in
  let arg =
    match arg_expr with
    | Literal (String s) -> string_object ctx s arg
    | _ -> arg
  in
  (* Parenthesize compound expressions that would bind incorrectly
     when followed by member access (.c_str() etc.) in templates. *)
  (* A compound expression, a mapping's call, or one written with a leading
     prefix pointer operator binds looser than the member access the text
     appends: [%a0.first] applied to a scrutinee written [*a0] came out as
     [*a0.first], the [.first] attaching to the pointer rather than the
     pointee.  See the scrutinee piece for why only [*] and [&] need it. *)
  if followed_by_dot || followed_by_subscript then begin
    check_leading_pointer_operator arg_expr arg;
    let next = if followed_by_dot then "." else "[" in
    if I.Written.parenthesised_before ~next arg_expr then str "(" ++ arg ++ str ")" else arg
  end
  (* A structured operation's body is an operand of the text it is spliced
     into, which nothing says binds looser than it. *)
  else
    match arg_expr with
    | Mapped_operation _ when (not delimited) && expr_precedence arg_expr < 16 -> str "(" ++ arg ++ str ")"
    | _ -> arg

(* Under [CRANE_CHECK_IR]: [e], written [printed], has a leading prefix
   pointer operator exactly where the tree says so
   ({!Cpp_ir.Written.written_with_leading_pointer_operator}). *)
and check_leading_pointer_operator e printed =
  if Base.Probe.checking () then
    let s = Pp.string_of_ppcmds printed in
    let rendered = String.length s > 0 && (s.[0] = '*' || s.[0] = '&') in
    if rendered <> I.Written.written_with_leading_pointer_operator e then
      Base.Probe.violation "leading pointer operator"
        Pp.(str "the expression written " ++ str s ++ str (if rendered then " begins" else " does not begin")
            ++ str " with a prefix pointer operator, which its tree says it "
            ++ str (if rendered then "does not" else "does"))

(* An instantiated mapping: its pieces in order, a type hole past the
   arguments the use supplies written erased; a block's [%result] spelled
   [result]. *)
and pp_foreign ?result ?(delimited = false) ctx env vl (fr : foreign) =
  let text_delimited = delimited in
  Base.Common.writes_custom fr.custom;
  let arg i = pp_cpp_type ctx false vl (Option.default I.Type.Any (List.nth_opt fr.types i)) in
  let piece ~negated ~delimited ~edge ~followed_by_dot ~followed_by_subscript : I.Foreign.piece -> _ = function
    | (Text _ | Type_argument _ | Element _) as p -> pp_type_piece fr.custom arg p
    | Yields -> (
      match fr.yields with
      | Some ty -> str (Pp.string_of_ppcmds (pp_cpp_type ctx false [] ty))
      | None ->
        CErrors.anomaly Pp.(str "Custom syntax: %ret with no type the call yields in " ++ GlobRef.print fr.custom) )
    | Value i -> (
      match List.nth_opt fr.values i with
      (* A conditional at the edge of a text that is itself an operand --
         [%scrut] as a conditional's condition -- is an operand of what
         surrounds the text, and [?:] binds looser than anything: it keeps
         the parentheses it prints with. *)
      | Some e when negated && open_text e -> str "(" ++ pp_cpp_expr ctx env [] e ++ str ")"
      | Some ((Conditional _ | Mapped_operation (_, Conditional _)) as e) when edge && not text_delimited ->
        pp_spliced ctx env ~delimited:false ~followed_by_dot ~followed_by_subscript e
      | Some e -> pp_spliced ctx env ~delimited ~followed_by_dot ~followed_by_subscript e
      | None -> CErrors.anomaly Pp.(str "Custom syntax: unbound term argument in " ++ GlobRef.print fr.custom) )
    | Result -> (
      match result with
      | Some name -> str name
      | None -> CErrors.anomaly Pp.(str "Custom syntax: %result outside a block in " ++ GlobRef.print fr.custom) )
    | Statement_end ->
      CErrors.anomaly Pp.(str "Custom syntax: a block's statement written as a term in " ++ GlobRef.print fr.custom)
  in
  (* Whether the text around a hole delimits a whole expression there: an
     opening bracket or a comma before it, a closing one or a comma after
     it, or nothing. *)
  let opens = function
    | None -> true
    | Some s ->
      let s = String.trim s in
      let n = String.length s in
      s = "" || String.contains "([{," s.[n - 1]
      || (s.[n - 1] = '=' && (n = 1 || not (String.contains "=!<>+-*/%&|^" s.[n - 2])))
  in
  let closes = function
    | None -> true
    | Some s ->
      let s = String.trim s in
      s = "" || String.contains ")]},;" s.[0]
  in
  (* Whether no text but blanks stands before or after a hole. *)
  let blank = List.for_all (function I.Foreign.Text s -> String.trim s = "" | _ -> true) in
  let rec pieces prev before acc : I.Foreign.piece list -> _ = function
    | [] -> acc
    | p :: rest ->
      let next = match rest with Text s :: _ -> Some s | [] -> None | _ -> Some "?" in
      let followed_by_dot = match next with Some s -> I.Written.member_follows s | None -> false in
      let followed_by_subscript = match next with Some s -> I.Written.subscript_follows s | None -> false in
      let delimited = opens prev && closes next in
      let edge = blank before || blank rest in
      let prev' = match p with Text s -> Some s | _ -> Some "?" in
      let negated = match prev with Some s -> String.ends_with ~suffix:"!" (String.trim s) | None -> false in
      pieces prev' (p :: before) (acc ++ piece ~negated ~delimited ~edge ~followed_by_dot ~followed_by_subscript p) rest
  in
  pieces None [] (mt ()) fr.pieces

(** Pretty-print a type with no parenthesization and no type-variable
    context; the common-case shorthand for {!pp_cpp_type}. *)
let pp_type ctx t = pp_cpp_type ctx false [] t

(** Print a template parameter's kind keyword: [typename], a template
    template parameter's head, or a concept constraint.

    A callable parameter ([Invocable]) is written [typename]; what it must
    accept goes in the [requires] clause ({!pp_requires_of_tparams}).  One
    whose constraint was never settled from its body
    ({!Cpp_passes.Constraints.settle}) is printed unconstrained -- a constraint
    guessed from its declared type could name the wrong operands.  Under
    [CRANE_CHECK_IR] none gets here: the seam checks that the constraints were
    settled ({!Cpp_passes.Pipeline.finish}). *)
let pp_template_type ctx : I.Resolved.phase I.Template.Parameter_kind.t -> _ = function
  | Typename -> str "typename"
  | Typename_default _ -> str "typename"
  | Template arity ->
    str "template <"
    ++ prlist_with_sep (fun () -> str ", ") (fun _ -> str "typename")
         (List.init arity Fun.id)
    ++ str "> class"
  | Invocable _ -> str "typename"
  | Concept (concept, _) when Unit_plan.Cpp_names.held_back_concept ctx concept ->
    str "typename"
  | Concept (concept, []) -> pp_concept_name_of_ref ctx concept
  | Concept (_, _ :: _) ->
    (* Multi-parameter concept: the constraint cannot be written inline
       ([C _tcI0] would apply C to only one argument), so declare the
       parameter as a plain [typename] and attach [requires C<_tcI0, …>]
       via {!pp_requires_of_tparams}. *)
    str "typename"

(** Print a complete template parameter including name and optional default *)
let pp_template_param ctx ((tt : I.Resolved.phase I.Template.Parameter_kind.t), id) =
  match tt with
  | Typename_default default_ty ->
    str "typename"
    ++ spc ()
    ++ Id.print id
    ++ str " = "
    ++ pp_type ctx default_ty
  | _ -> pp_template_type ctx tt ++ spc () ++ Id.print id

(** [template <...> ] prefix for a declaration, or nothing when the parameter
    list is empty. *)
let pp_template_header ctx = function
  | [] -> mt ()
  | tparams -> str "template <" ++ pp_list (pp_template_param ctx) tparams ++ str "> "

(** Print a template parameter for a re-declaration: same kind, but without the
    default argument, which C++ allows to appear only once per parameter. *)
let pp_template_param_redecl ctx (tt, id) = pp_template_type ctx tt ++ spc () ++ Id.print id

(** Build a [requires] clause from template parameters that have callable
    constraints.  Each [Invocable (invs, cod)] with parameter name [F] becomes
    [std::is_invocable_r_v<cod, F &, dom1 &, dom2 &, ...>].  Returns [None]
    when no constrained parameters are present.  In BDE mode, uses
    [bsl::is_invocable_r_v] instead.

    A multi-parameter concept constraint, which cannot be written in the
    parameter list, is written here as [C<id, args...>].

    @param tparams  list of [(kind, id)] pairs from the surrounding
                    template parameter declaration
    @return [Some pp] where [pp] is the full [requires ...] clause, or [None]
            if no [Invocable] or multi-parameter [Concept] parameter is
            present *)
let pp_requires_of_tparams ctx tparams =
  let invocable_r =
    if String.equal (Base.Table.std_lib ()) "BDE" then "bsl::is_invocable_r_v"
    else "std::is_invocable_r_v"
  in
  let clauses =
    List.filter_map
      (fun ((tt : I.Resolved.phase I.Template.Parameter_kind.t), id) ->
        match tt with
        (* What a callable must accept was settled from the body before
           printing: see {!Cpp_passes.Constraints.settle}. *)
        | Invocable (invs, cod) ->
          writes_standard "type_traits";
          let operand (cat : I.Template.Value_category.t) (ty : ty) =
            pp_type ctx
              ( match cat with
              | Mutable_lvalue -> Reference (Lvalue, ty)
              | Const_lvalue -> Reference (Lvalue, Const ty)
              | Xvalue -> Reference (Forwarding, ty)
              | Prvalue -> ty )
          in
          let clause (inv : _ I.Template.Invocation.t) =
            str invocable_r ++ str "<"
            ++ pp_type ctx cod
            ++ str ", "
            ++ operand inv.callable (Variable (Named id))
            ++ List.fold_left
                 (fun acc (cat, ty) -> acc ++ str ", " ++ operand cat ty)
                 (mt ()) inv.args
            ++ str ">"
          in
          Some (prlist_with_sep (fun () -> str " && ") clause invs)
        | Concept (concept, _) when Unit_plan.Cpp_names.held_back_concept ctx concept -> None
        | Concept (concept, (_ :: _ as args)) ->
          (* Multi-parameter concept constraint: [C<_tcI0, T1, …>].  The
             constrained parameter [id] is the first concept argument, the
             kept type args follow.  Emitting this as a [requires] clause is
             what enforces the Rocq typeclass interface at the use site
             instead of an unconstrained [typename] (CWE-693 / CWE-345). *)
          Some
            ( pp_concept_name_of_ref ctx concept ++ str "<"
            ++ Id.print id
            ++ List.fold_left
                 (fun acc ty -> acc ++ str ", " ++ pp_type ctx ty)
                 (mt ()) args
            ++ str ">" )
        | _ -> None)
      tparams
  in
  match clauses with
  | [] -> None
  | [c] -> Some (str "  requires " ++ c)
  | _ ->
    Some
      ( str "  requires "
      ++ List.hd clauses
      ++ List.fold_left
           (fun acc c -> acc ++ fnl () ++ str "      && " ++ c)
           (mt ()) (List.tl clauses) )

(** A struct's template head: its parameters, and the constraint its
    concept-kinded parameters and its own [requires] clause make.  The
    definition and a constrained forward declaration print it here, so a
    re-declaration repeats the constraint token for token -- which is what
    makes the compiler see the two as one. *)
let struct_template_head ~pp_param ctx env tparams cstr =
  match tparams with
  | [] -> mt ()
  | _ ->
    let args = pp_list pp_param tparams in
    let req = pp_requires_of_tparams ctx tparams in
    let cstr_pp = match (req, cstr) with
      | None, None -> mt ()
      | Some r, None -> r ++ fnl ()
      | None, Some c -> pp_cpp_expr ctx env [] c ++ fnl ()
      | Some r, Some c -> r ++ str " && " ++ pp_cpp_expr ctx env [] c ++ fnl ()
    in
    (str "template <" ++ args ++ str ">")
    ++ cstr_pp

(** Where a member is being written.

    A member's signature is spelled the same in all three places, so one
    printer serves them: what differs is the name it is written under, and
    whether the body follows. *)
type member_mode =
  | Inline  (** In the struct, with its body. *)
  | Declared  (** In the struct, without its body: ends at the [;]. *)
  | Defined of Pp.t * tparams
      (** Out of line, under the given qualifier, for a struct with the given
          template parameters. *)

(** The [template <...>] line a struct's parameters call for, if any. *)
let pp_owner_template ctx = function
  | [] -> mt ()
  | tps -> (str "template <" ++ pp_list (pp_template_param ctx) tps ++ str ">") ++ fnl ()

(** Pretty-print a single struct field as C++ source.

    @param struct_name  the enclosing struct's pretty-printed name, forwarded
                        to constructor and destructor printers that need it
    @param env          name environment for sub-expression pretty-printing *)
let rec pp_cpp_field ~(struct_name : Pp.t) ?(mode = Inline) ctx env (f : field) =
  let out_of_line = match mode with Defined _ -> true | Inline | Declared -> false in
  Docs.member ctx ~out_of_line f ++ pp_undocumented_field ~struct_name ~mode ctx env f

(** {!pp_cpp_field} without the member's comment. *)
and pp_undocumented_field ~(struct_name : Pp.t) ~mode ctx env (f : field) =
  match f with
  | Data (id, ty) -> pp_type ctx ty ++ str " " ++ Id.print id ++ str ";"
  | Entity_data (id, ty) ->
    (* A field's name lives in its struct, not in the enclosing namespace, so
       it must not be registered as occupying one: a field named after a type
       the same module refers to would otherwise look like a clash and send
       that type through a duplicate wrapper.  Reads spell the field the same
       way (see [Project]). *)
    pp_type ctx ty ++ str " " ++ str (short_name ctx Type id) ++ str ";"
  | Method
      {
        name = mf_name;
        type_params = mf_tparams;
        return_type = mf_ret_type;
        params = mf_params;
        body = mf_body;
        receiver = mf_receiver;
        is_inline = mf_is_inline;
        constexpr = mf_constexpr;
        is_noexcept = mf_is_noexcept;
        is_conversion = mf_is_conversion;
        _;
      } ->
    let const_s =
      match mf_receiver with
      | Static -> mt ()
      | Instance {is_const; ref_qualifier; _} -> (
        (if is_const then str " const" else mt ())
        ++
        match ref_qualifier with
        | Any -> mt ()
        | Lvalue -> str " &"
        | Rvalue -> str " &&" )
    in
    let mf_is_static = match mf_receiver with Static -> true | Instance _ -> false in
    let noexcept_s = if mf_is_noexcept then str " noexcept" else mt () in
    (* [static] belongs to the declaration alone, and an out-of-line
       definition in a header needs [inline] unless a template already
       exempts it from the one-definition rule ({!defined_in_header}). *)
    let static_s =
      match mode with
      | Defined _ -> mt ()
      | Inline | Declared -> if mf_is_static then str "static " else mt ()
    in
    let inline_s =
      match mode with
      | Inline -> if mf_is_inline then str "inline " else mt ()
      | Declared -> mt ()
      | Defined (_, owner_tps) ->
        if owner_tps = [] && mf_tparams = [] then defined_in_header ctx else mt ()
    in
    let body_s = pp_list_stmt (pp_cpp_stmt ctx env []) mf_body in
    let read = I.Written.reads_as_printed mf_body in
    let params_s =
      pp_list
        (fun (id, ty) ->
          if
            (not (read id))
            && not (String.equal (Id.to_string mf_name) "operator=")
          then pp_type ctx ty
          else pp_type ctx ty ++ str " " ++ Id.print id)
        mf_params
    in
    let template_s =
      match mf_tparams with
      | [] -> mt ()
      | _ ->
        let args = pp_list (pp_template_param ctx) mf_tparams in
        let req = pp_requires_of_tparams ctx mf_tparams in
        str "template <" ++ args ++ str ">" ++ fnl ()
        ++ ( match req with
           | None -> mt ()
           | Some r -> r ++ fnl () )
    in
    let qualifier = if may_be_constexpr mf_constexpr then str "constexpr " else mt () in
    let owner_template_s, qual_s =
      match mode with
      | Defined (qual, owner_tps) ->
        (pp_owner_template ctx owner_tps, qual ++ str "::")
      | Inline | Declared -> (mt (), mt ())
    in
    (* A conversion function has no return type of its own -- its name is the
       type it converts to -- and none of the qualifiers apply. *)
    let head =
      h
        ( inline_s
        ++ ( if mf_is_conversion then
               qual_s ++ str "operator " ++ pp_type ctx mf_ret_type
             else
               static_s ++ qualifier ++ pp_type ctx mf_ret_type ++ str " "
               ++ qual_s ++ Id.print mf_name )
        ++ pp_par true params_s
        ++ const_s
        ++ noexcept_s )
    in
    owner_template_s
    ++ template_s
    ++
    ( match mode with
    | Declared -> head ++ str ";"
    | Inline | Defined _ -> head ++ str " {" ++ fnl () ++ body_s ++ str "}" )
  | Constructor
      { type_params = fc_tparams; params = fc_params; delegate; inits = fc_inits; body = fc_body; explicit = fc_explicit;
        noexcept = fc_noexcept; from_instantiation = _ } ->
    let sname = struct_name in
    let template_s =
      match fc_tparams with
      | [] -> mt ()
      | _ ->
        str "template <" ++ pp_list (pp_template_param ctx) fc_tparams ++ str ">"
        ++ fnl ()
    in
    let params_s =
      pp_list (fun (id, ty) -> pp_type ctx ty ++ str " " ++ Id.print id) fc_params
    in
    let init_s =
      match (delegate, fc_inits) with
      | Some e, _ -> str " : " ++ sname ++ str "(" ++ pp_cpp_expr ctx env [] e ++ str ")"
      | None, [] -> mt ()
      | None, _ ->
        str " : "
        ++ pp_list
             (fun (member, expr) ->
               Id.print member ++ str "(" ++ pp_cpp_expr ctx env [] expr ++ str ")" )
             fc_inits
    in
    let explicit_s = if fc_explicit then str "explicit " else mt () in
    let noexcept_s = if fc_noexcept then str " noexcept" else mt () in
    let head =
      (explicit_s ++ sname ++ pp_par true params_s ++ noexcept_s ++ init_s)
    in
    template_s
    ++ ( match fc_body with
       | [] -> head ++ str " {}"
       | _ ->
         head ++ str " {" ++ fnl ()
         ++ pp_list_stmt (pp_cpp_stmt ctx env []) fc_body
         ++ str "}" )
  | Destructor body ->
    let sname = struct_name in
    ( match mode with
    | Declared -> (str "~" ++ sname ++ str "();")
    | Inline ->
      (str "~" ++ sname ++ str "() {")
      ++ fnl ()
      ++ pp_list_stmt (pp_cpp_stmt ctx env []) body
      ++ fnl ()
      ++ str "}"
    | Defined (qual, owner_tps) ->
      pp_owner_template ctx owner_tps
      ++ h
           ( (if owner_tps = [] then defined_in_header ctx else mt ())
           ++ qual ++ str "::~" ++ sname ++ str "() {" )
      ++ fnl ()
      ++ pp_list_stmt (pp_cpp_stmt ctx env []) body
      ++ fnl ()
      ++ str "}" )
  | Nested_struct (_, id, fields) ->
    let fields_s =
      pp_cpp_fields_with_vis ctx ~struct_name:(Id.print id) env fields
    in
    (str "struct " ++ Id.print id ++ str " {")
    ++ fnl ()
    ++ fields_s
    ++ fnl ()
    ++ str "};"
  | Deferred_struct {name = dfs_name; selves = dfs_selves; fields = dfs_fields} ->
    let tmpl = Id.to_string dfs_name ^ "_" in
    h
      ( str "template <"
      ++ pp_list
           (fun (id, ty) ->
             str "typename " ++ Id.print id ++ str " = "
             ++ pp_cpp_type ctx false [] ty )
           dfs_selves
      ++ str "> struct " ++ str tmpl ++ str " {" )
    ++ fnl ()
    ++ prlist_with_sep fnl
         (fun (id, ty) -> (pp_cpp_type ctx false [] ty ++ spc () ++ Id.print id ++ str ";"))
         dfs_fields
    ++ fnl ()
    ++ str "};"
    ++ fnl ()
    ++ (str "using " ++ Id.print dfs_name ++ str " = " ++ str tmpl ++ str "<>;")
  | Nested_type_alias (tparams, id, ty) ->
    h
      ( ( if tparams = [] then mt ()
          else
            str "template <"
            ++ pp_list (pp_template_param ctx) tparams
            ++ str "> " )
      ++ str "using "
      ++ Id.print id
      ++ str " = "
      ++ pp_type ctx ty
      ++ str ";" )
  | Out_of_line_declaration m ->
    pp_cpp_field ctx ~struct_name ~mode:Declared env (I.Field.of_out_of_line m)
  | Deleted_default_constructor ->
    let sname = struct_name in
    (sname ++ str "() = delete;")
  | Defaulted_special_members ->
    let sname = struct_name in
    (* A user-declared destructor suppresses the implicit move ctor/assign and
       deprecates the implicit copies; declaring the moves would then delete the
       implicit copies.  Re-default all four so the value keeps cheap move
       semantics (no refcount bump) while staying copyable.  No exception
       specification: a defaulted move is noexcept exactly when its members'
       moves are, and a payload of a generic type may throw -- spelling
       [noexcept] would turn that throw into [std::terminate]. *)
    (sname ++ str "(const " ++ sname ++ str "&) = default;")
    ++ fnl ()
    ++ (sname ++ str "& operator=(const " ++ sname ++ str "&) = default;")
    ++ fnl ()
    ++ (sname ++ str "(" ++ sname ++ str "&&) = default;")
    ++ fnl ()
    ++ (sname ++ str "& operator=(" ++ sname ++ str "&&) = default;")

(** Print the body of a struct: groups fields by [(visibility, section_tag)],
    emits [public:]/[private:] labels only when necessary, and inserts
    section-tag comments (e.g. [// TYPES], [// DATA]).

    @param struct_name  forwarded to {!pp_cpp_field} for constructor/destructor
    @param env          name environment for sub-expression pretty-printing
    @param fields       list of [(field, visibility, section_tag)] triples *)
and pp_cpp_fields_with_vis ~(struct_name : Pp.t) ctx env fields =
  (* Group consecutive fields by (visibility, section_tag) *)
  let rec group_fields current_vis current_tag acc result = function
    | [] ->
      if acc = [] then
        List.rev result
      else
        List.rev ((current_vis, current_tag, List.rev acc) :: result)
    | (fld, vis, tag) :: rest ->
      if vis = current_vis && tag = current_tag then
        group_fields current_vis current_tag (fld :: acc) result rest
      else
        let result' =
          if acc = [] then
            result
          else
            (current_vis, current_tag, List.rev acc) :: result
        in
        group_fields vis tag [fld] result' rest
  in
  let groups = group_fields I.Field.Visibility.Public I.Field.Section.Untagged [] [] fields in
  (* Check if we need visibility labels (only if mixed or all private) *)
  let needs_labels =
    match groups with
    | [] -> false
    | _ ->
      let all_public = List.for_all (fun (vis, _, _) -> vis = I.Field.Visibility.Public) groups in
      not all_public
  in
  let section_tag_str : I.Field.Section.t -> _ = function
    | Types -> Some "// TYPES"
    | Data -> Some "// DATA"
    | Creators -> Some "// CREATORS"
    | Manipulators -> Some "// MANIPULATORS"
    | Accessors -> Some "// ACCESSORS"
    | Untagged -> None
  in
  (* When printing groups, only emit visibility label when it changes *)
  let rec pp_groups prev_vis = function
    | [] -> mt ()
    | [(vis, tag, flds)] ->
      let vis_pp =
        if needs_labels && vis <> prev_vis then
          let vis_str =
            match vis with
            | I.Field.Visibility.Public -> "public:"
            | Private -> "private:"
          in
          str vis_str ++ fnl ()
        else
          mt ()
      in
      let tag_pp =
        match section_tag_str tag with
        | Some s -> str ("  " ^ s) ++ fnl ()
        | None -> mt ()
      in
      vis_pp ++ tag_pp ++ pp_list_stmt (pp_cpp_field ctx ~struct_name env) flds
    | (vis, tag, flds) :: rest ->
      let vis_pp =
        if needs_labels && vis <> prev_vis then
          let vis_str =
            match vis with
            | I.Field.Visibility.Public -> "public:"
            | Private -> "private:"
          in
          str vis_str ++ fnl ()
        else
          mt ()
      in
      let tag_pp =
        match section_tag_str tag with
        | Some s -> str ("  " ^ s) ++ fnl ()
        | None -> mt ()
      in
      vis_pp
      ++ tag_pp
      ++ pp_list_stmt (pp_cpp_field ctx ~struct_name env) flds
      ++ fnl ()
      ++ pp_groups vis rest
  in
  pp_groups I.Field.Visibility.Public groups

(** Generate a Meyers' singleton accessor for a static data member. Wraps the
    initializer in a function with a local [static const] variable, guaranteeing
    initialization on first use. This avoids the static initialization order
    fiasco for template static inline members whose initialization order
    relative to other inline variables is unspecified.

    The accessor was planned before rendering ({!Files.plan_accessors}), so that
    call sites append [()] after the template arguments (see {!pp_cpp_expr}).

    @param env      name environment (passed through for sub-expression use)
    @param id       global reference identifying the data member (used for the
                    function name; under [CRANE_CHECK_IR], checked to be one of
                    the planned accessors)
    @param ty       C++ type of the data member; [const] modifier is stripped
                    before use inside the function body
    @param expr_pp  already pretty-printed initializer expression *)
let pp_meyers_singleton ctx env id (ty : ty) expr_pp =
  if Base.Probe.checking () then
    if not (is_template_static_accessor ctx.unit (modpath_of_r id) (label_of_r id)) then
      Base.Probe.violation "template static accessors"
        Pp.(str "the accessor " ++ GlobRef.print id ++ str " was printed without being planned");
  let bare_ty =
    match ty with
    | Const inner -> inner
    | _ -> ty
  in
  h
    ( str "static const "
    ++ pp_type ctx bare_ty
    ++ str "& "
    ++ str (declared_name ctx Type id)
    ++ str "() {" )
  ++ fnl ()
  ++ str "  static const "
  ++ pp_type ctx bare_ty
  ++ str " v = "
  ++ expr_pp
  ++ str ";"
  ++ fnl ()
  ++ str "  return v;"
  ++ fnl ()
  ++ str "}"

(** The name the struct wrapping [id] at namespace scope is written under at
    the position [ctx] ({!Unit_plan.Cpp_names.wrapper_name_from}). *)
let nspace_wrapper_name ctx id = wrapper_name_from (declared_name ctx) id

(** Whether the wrapper [w] of the declaration [members] and the struct
    inside it are written as one struct, as {!Entities} decided where it built
    the wrapper ({!Cpp_ir.Decl.Namespace.wrapper}).  Under [CRANE_CHECK_IR] the
    decision is asked again of what is printed: a sole struct, and a wrapper
    no other declaration of its module was planned into. *)
let nspace_merges ctx (w : I.Decl.Namespace.wrapper) (members : decl list) =
  ( if Base.Probe.checking () then
      let asked =
        (match members with [Struct _] -> true | _ -> false)
        && not (in_unmerged_wrapper_named ctx.unit (short_name ctx Type w.ref_) w.ref_)
      in
      if asked <> w.merges then
        Base.Probe.violation "wrapper merges"
          Pp.(
            str "the wrapper of " ++ str (nspace_wrapper_name ctx w.ref_) ++ str " was built "
            ++ str (if w.merges then "merged" else "unmerged")
            ++ str " and is printed around declarations it does not merge that way") );
  w.merges

(** The name the struct of [id] is defined under. *)
let struct_definition_name ctx id = Base.Cpp_name.pp (Unit_plan.Cpp_names.definition_name ctx Struct_definition id)

(** The name the scoped enum of [r] is defined under. *)
let enum_definition_name ctx r = Base.Cpp_name.pp (Unit_plan.Cpp_names.definition_name ctx Enum_definition r)

(** The forward declaration of a struct or a scoped enum defined later: a
    struct's template head repeats the definition's constraint
    ({!struct_template_head}), without defaults. *)
let pp_forward_declaration ctx env : Cpp_ast.defined -> _ = function
  | Defined_struct {struct_; name; tparams; constraint_} ->
    let name =
      match name with As_defined -> struct_definition_name ctx struct_
        | As_inductive_wrapper -> str (nspace_wrapper_name ctx struct_) in
    struct_template_head ~pp_param:(pp_template_param_redecl ctx) ctx env tparams constraint_
      ++ str "struct " ++ name ++ str ";"
  | Defined_enum r -> str "enum class " ++ enum_definition_name ctx r ++ str ";"

let start_file_scope_census ?(written = Core.Ref.Can.Set.empty) () = file_scope_types_written := written

let file_scope_census () = !file_scope_types_written

(** Under [CRANE_CHECK_IR], the types the file [file] introduced at file
    scope must be the ones planned for it. *)
let check_file_scope_types ~file =
  if Base.Probe.checking () then begin
    let written = !file_scope_types_written and planned = Unit_plan.Cpp_state.file_scope_types_of file in
    file_scope_types_written := Core.Ref.Can.Set.empty;
    if not (Core.Ref.Can.Set.equal written planned) then
      let refs s = Pp.prlist_with_sep Pp.pr_comma GlobRef.print (Core.Ref.Can.Set.elements s) in
      Base.Probe.violation "file-scope types"
        Pp.(
          str "the " ++ str (Base.Common.file_name file) ++ str " introduced "
          ++ refs (Core.Ref.Can.Set.diff written planned)
          ++ str " unplanned, and not "
          ++ refs (Core.Ref.Can.Set.diff planned written) )
  end

(** [pp_initialiser ctx env ty e] prints [e] as the initialiser of something
    declared with type [ty].

    An {!Cpp_ir.Expr.Abort} never returns, so the type it should be spelled with comes
    entirely from where it sits; here that is [ty].  Everywhere else the
    expression printer already knows enough. *)
let rec pp_initialiser ctx env (ty : ty) (e : expr) =
  match e with
  | Abort (msg, _) ->
    writes_standard "stdexcept";
    (* The lambda returns by value, so a top-level [const] on [ty] says
       nothing and [-Wignored-qualifiers] rejects it. *)
    let ret_ty = match ty with Const t -> t | t -> t in
    str "([]() -> "
    ++ pp_type ctx ret_ty
    ++ str " { throw "
    ++ str (sn ctx.unit).logic_error
    ++ str "(\""
    ++ str (I.String_literal.escape msg)
    ++ str "\"); })()"
  | _ -> pp_cpp_expr ctx env [] e

(** Pretty-print a finished declaration as C++ source: every type here is
    spelled the way it will be written out, and the passes that settle a
    declaration ({!Cpp_passes.Pipeline.finish}) have already run.

    @param ctx  where it is written, as the scopes entered from where the
                declaration of the tree holding it is written say
    @param env  name environment for sub-expression and sub-type printers *)
and pp_cpp_decl ctx env (d : decl) = Docs.decl ctx d ++ pp_undocumented_decl ctx env d

(** {!pp_cpp_decl} without the declaration's comment. *)
and pp_undocumented_decl ctx env (d : decl) =
  note_file_scope_type ctx d;
  match d with
  | Template (temps, cstr, inner) -> pp_template_decl ctx env temps cstr inner
  | Namespace (None, decls) ->
    let ds = pp_list_stmt (pp_cpp_decl ctx env) decls in
    (str "namespace " ++ str "{") ++ fnl () ++ ds ++ fnl () ++ str "};"
  | Namespace (Some w, members) -> pp_wrapper_nspace ctx env w members
  | d -> pp_leaf_decl ctx env d

(** A template head and the declaration it introduces. *)
and pp_template_decl ctx env temps cstr (inner : decl) =
  match inner with
  | Variable {ref_ = id; type_ = ty; init = e; _} when ctx.in_struct ->
    let expr_pp = pp_initialiser ctx env ty e in
    template_head ctx env temps cstr ++ pp_meyers_singleton ctx env id ty expr_pp
  | _ -> template_head ctx env temps cstr ++ pp_undocumented_decl ctx env inner

(** A template head with its constraint.  A default may be given once per
    parameter.  Which printing gives it is decided in the declarations: a
    definition written after its declaration has had its defaults stripped
    ({!Function_entity.definition_after_declaration}). *)
and template_head ctx env temps cstr =
  let args = pp_list (pp_template_param ctx) temps in
  let req = pp_requires_of_tparams ctx temps in
  let cstr_pp = match (req, cstr) with
    | None, None -> mt ()
    | Some r, None -> r ++ fnl ()
    | None, Some c -> pp_cpp_expr ctx env [] c ++ fnl ()
    | Some r, Some c -> r ++ str " && " ++ pp_cpp_expr ctx env [] c ++ fnl ()
  in
  (str "template <" ++ args ++ str ">") ++ cstr_pp

(** A namespace-scope wrapper struct around [members], merged with its sole
    struct child where it can be. *)
and pp_wrapper_nspace ctx env (w : I.Decl.Namespace.wrapper) (members : decl list) =
  let struct_name_str = nspace_wrapper_name ctx w.ref_ in
  (* The decision the out-of-line definition of a member reads too: the
     member carries its wrapper ({!Member_hoist}), so the two cannot drift
     apart. *)
  let merges = nspace_merges ctx w members in
  (* Merged, the wrapper is the struct it holds, and carries its comment. *)
  ( match (members, merges) with [(Struct _ as d)], true -> Docs.decl ctx d | _ -> mt () )
  ++
  ( match (members, merges) with
  | ( [
        Struct
          {
            ref_ = ds_ref;
            fields;
            type_params = [];
            needs_shared_from_this = sft;
            _;
          };
      ],
      true ) ->
    (* MERGE non-template: struct Nat { ... } *)
    let struct_name = str struct_name_str in
    let f_s =
      entering_from ctx [In_struct; Inductive_struct ds_ref]
        (fun ctx -> pp_cpp_fields_with_vis ~struct_name ctx env fields) in
    let inherit_clause =
      if sft then
        str " : public " ++ str (sn ctx.unit).enable_from_this ++ str "<"
        ++ struct_name
        ++ str ">"
      else
        mt ()
    in
    str "struct "
    ++ struct_name
    ++ inherit_clause
    ++ str " {"
    ++ fnl ()
    ++ f_s
    ++ fnl ()
    ++ str "};"
  | ( [
        Struct
          {
            ref_ = ds_ref;
            fields;
            type_params = temps;
            constraint_ = cstr;
            needs_shared_from_this = sft;
          };
      ],
      true ) ->
    (* MERGE template: template<typename A> struct List { ... } *)
    let struct_name = str struct_name_str in
    let f_s =
      entering_from ctx [In_struct; In_template; Inductive_struct ds_ref]
        (fun ctx -> pp_cpp_fields_with_vis ~struct_name ctx env fields)
    in
    let args = pp_list (pp_template_param ctx) temps in
    let req = pp_requires_of_tparams ctx temps in
    let cstr_pp = match (req, cstr) with
      | None, None -> mt ()
      | Some r, None -> r ++ fnl ()
      | None, Some c -> pp_cpp_expr ctx env [] c ++ fnl ()
      | Some r, Some c -> r ++ str " && " ++ pp_cpp_expr ctx env [] c ++ fnl ()
    in
    let inherit_clause =
      if sft then
        let type_args = pp_list (fun (_, id) -> Id.print id) temps in
        str " : public " ++ str (sn ctx.unit).enable_from_this ++ str "<"
        ++ struct_name
        ++ str "<"
        ++ type_args
        ++ str ">>"
      else
        mt ()
    in
    (str "template <" ++ args ++ str ">")
    ++ cstr_pp
    ++ str "struct "
    ++ struct_name
    ++ inherit_clause
    ++ str " {"
    ++ fnl ()
    ++ f_s
    ++ fnl ()
    ++ str "};"
  | _ ->
    (* No merge: keep wrapper struct (has pending decls or multiple
       children) *)
    let ds = enter_from ctx In_struct (fun ctx -> pp_list_stmt (pp_cpp_decl ctx env) members) in
    (str "struct " ++ str struct_name_str ++ str " {")
    ++ fnl ()
    ++ ds
    ++ fnl ()
    ++ str "};" )

(** A declaration with no declaration nested inside it. *)
and pp_leaf_decl ctx env (d : decl) =
  match d with
  (* Taken apart by {!pp_cpp_decl}. *)
  | Template _ | Namespace _ -> assert false
  | Function {path; return_type = ret_ty; constexpr = df_constexpr; shape; _} ->
    let ids = I.Function.path_entries path in
    (* A definition is either out-of-line in a .cpp file or inline in a
       template struct; a declaration is always the forward declaration of an
       out-of-line definition.  That is the whole difference between the two
       shapes here: a declaration never names the enclosing struct, never
       qualifies for [constexpr] (which needs the definition in the header),
       and ends at the semicolon. *)
    let is_def = match shape with Definition _ -> true | Declaration _ -> false in
    (* A definition outside every struct body is a member of the struct its
       declaration's scope names, as planned; so is every name written in it
       that the struct declares. *)
    let owner = fst path.outer in
    enter_from ctx (Function {owner; defines = is_def; scope = out_of_line_scope ctx owner}) @@ fun ctx ->
    let scope = ctx.scope in
    let pp_fun_name n =
      match n with
      | GlobRef.VarRef v when is_def -> str (Id.to_string v)
      | _ -> pp_global ctx Type n
    in
    let base_name =
      prlist_with_sep
        (fun () -> str "::")
        (fun (n, tys) ->
          match tys with
          | [] -> pp_fun_name n
          | _ -> pp_fun_name n ++ str "<" ++ pp_list (pp_type ctx) tys ++ str ">" )
        ids
    in
    let is_lifted =
      match fst path.outer with GlobRef.VarRef _ -> true | _ -> false
    in
    let name =
      match scope with
      | Some {scope = ol_scope; _} when not is_lifted -> str (Core_plan.Scope_plan.qualifier ol_scope) ++ str "::" ++ base_name
      | _ -> base_name
    in
    (* Anything the name says beyond a bare identifier -- a [::] qualifier or
       an explicit template argument list -- means it is being written from
       outside the struct that declares it. *)
    let is_qualified =
      path.inner <> [] || snd path.outer <> []
    in
    let is_struct_member = is_qualified || ctx.in_struct in
    let is_out_of_struct_def = Option.has_some scope in
    let static_kw =
      if is_struct_member && ((not is_def) || not is_out_of_struct_def) then
        str "static "
      else mt ()
    in
    let params_s, qualifier, tail =
      match shape with
      | Definition (params, body) ->
        let body_s = pp_list_stmt (pp_cpp_stmt ctx env []) body in
        let read = I.Written.reads_as_printed body in
        let params_s =
          pp_list
            (fun (id, ty) ->
              if not (read id) then pp_type ctx ty
              else pp_type ctx ty ++ str " " ++ Id.print id)
            params
        in
        let qualifier =
          if may_be_constexpr df_constexpr && ctx.in_struct && not is_out_of_struct_def
          then str "constexpr "
          else mt ()
        in
        (* The body starts a line: a comment opening it is the body's, not
           a trailing comment on the line of the brace ({!Layout}). *)
        (params_s, qualifier, str "{" ++ fnl () ++ body_s ++ str "}")
      | Declaration params ->
        let params_s =
          pp_list
            (fun (id, ty) ->
              match id with
              | Some id -> pp_type ctx ty ++ str " " ++ Id.print id
              | None -> pp_type ctx ty )
            params
        in
        (params_s, mt (), str ";")
    in
    h
      ( static_kw
      ++ qualifier
      ++ pp_type ctx ret_ty
      ++ str " "
      ++ name
      ++ pp_par true params_s )
    ++ tail
  | Struct
      {
        ref_ = id;
        fields;
        type_params = tparams;
        constraint_ = cstr;
        needs_shared_from_this = sft;
      } ->
    let struct_name = struct_definition_name ctx id in
    note_file_scope_name ctx id;
    if Base.Probe.checking () then if ctx.in_struct then
      printed_nested_struct (Pp.string_of_ppcmds struct_name) (Global id);
    let f_s =
      entering_from ctx
        (Unit_plan.Cpp_resolution.Inductive_struct id :: (if tparams = [] then [] else [In_template]))
        (fun ctx -> pp_cpp_fields_with_vis ~struct_name ctx env fields)
    in
    let tmpl = struct_template_head ~pp_param:(pp_template_param ctx) ctx env tparams cstr in
    let inherit_clause =
      if sft then
        match
          tparams
        with
        | [] ->
          str " : public " ++ str (sn ctx.unit).enable_from_this ++ str "<"
          ++ struct_name
          ++ str ">"
        | _ ->
          let type_args = pp_list (fun (_, tid) -> Id.print tid) tparams in
          str " : public " ++ str (sn ctx.unit).enable_from_this ++ str "<"
          ++ struct_name
          ++ str "<"
          ++ type_args
          ++ str ">>"
      else
        mt ()
    in
    tmpl
    ++ str "struct "
    ++ struct_name
    ++ inherit_clause
    ++ str " {"
    ++ fnl ()
    ++ f_s
    ++ fnl ()
    ++ str "};"
  | Variable {ref_ = id; type_ = ty; init = e; constexpr = da_constexpr} ->
    let expr_pp = pp_initialiser ctx env ty e in
    if ctx.in_template || (ctx.in_struct && Base.Common.get_force_cross_file_qualification ()) then
      (* In template context or separate-extraction struct: use Meyers
         singleton so that module-type-parameter references via L::val()
         work for both template and non-template implementing modules. *)
      pp_meyers_singleton ctx env id ty expr_pp
    else
      (* A value written as a literal of a literal type is a constant
         expression: [constexpr] says so, and lets it stand in a
         [static_assert] or a template argument. *)
      let literal = may_be_constexpr da_constexpr in
      let ty = match ty with Const t when literal -> t | t -> t in
      (* A [static inline] variable is initialised in a translation unit
         only if that unit names it: clang emits it nowhere else.  One that
         only a function body reads is then initialised only where that body
         is compiled -- the [.cpp] -- and another unit's initialiser calling
         the function runs first if its unit is linked first, reading the
         variable before it holds its value.  [[gnu::used]] has every unit
         including the header initialise it, before what follows it.  At
         namespace scope a [const] variable is one per unit, each initialised
         by its own unit, so the function reads its own unit's: [inline]
         makes it one variable. *)
      let static_kw =
        match (ctx.in_struct, literal) with
        | true, true -> str "static constexpr "
        | true, false when Unit_plan.Cpp_names.read_by_a_function ctx id -> str "[[gnu::used]] static inline "
        | true, false -> str "static inline "
        (* Declared [extern] in the header ({!Entities.function_views}). *)
        | false, _ when ctx.file = Base.Common.Impl -> mt ()
        | false, false when Unit_plan.Cpp_names.read_by_a_function ctx id -> str "[[gnu::used]] inline "
        | false, true -> str "inline constexpr "
        | false, false -> mt ()
      in
      (* An initialiser holding a lambda that captures is invoked in place
         already ({!Cpp_passes.Erasure.invoke_capturing_initialisers}). *)
      h
        ( static_kw
        ++ pp_type ctx ty
        ++ str " "
        ++ str (declared_name ctx Type id)
        ++ str " = "
        ++ expr_pp
        ++ str ";" )
  | Concept (id, cstr) ->
    h
      ( str "concept "
      ++ pp_concept_name_of_ref ctx id
      ++ str " = "
      ++ pp_cpp_expr ctx env [] cstr
      ++ str ";" )
  | Type_alias u ->
    (* The template parameter names are also the scope the right-hand side's
       type variables are read in: a parameterised alias names them once. *)
    let vl = List.map snd u.type_params in
    let def =
      match u.rhs with
      | None -> mt ()
      | Some ty -> str " =" ++ spc () ++ pp_cpp_type ctx false vl ty
    in
    let note =
      match u.note with None -> mt () | Some s -> str (" /* " ^ s ^ " */")
    in
    ( pp_template_header ctx u.type_params
      ++ str "using "
      ++ str (declared_name ctx Type u.name)
      ++ def
      ++ note
      ++ str ";" )
  | Extern_variable (r, ty) ->
    h (str "extern " ++ pp_type ctx ty ++ str " " ++ str (declared_name ctx Type r) ++ str ";")
  | Struct_forward_declaration (tparams, r) ->
    (* Named as the definition below is ({!struct_definition_name}). *)
    (pp_template_header ctx tparams ++ str "struct " ++ struct_definition_name ctx r ++ str ";")
  | Member_definition {owner = dm_owner; enclosing = dm_enclosing; type_params = dm_tparams; member = dm_field} ->
    (* The struct is behind us, so its own name is no longer in scope: the
       member is written under the qualifier that names it from outside.

       An inductive wrapped in a namespace struct is spelled [Outer::inner],
       and its own name is not capitalised -- the capitalisation below is the
       namespace struct's name, which is only the whole answer when the
       inductive was promoted into it and has no struct of its own. *)
    (* Two names, because they answer different questions: [own_name] is what
       the struct calls itself, which is what a destructor repeats, and [sname]
       is how the outside reaches it. *)
    let own_name, sname =
      match dm_enclosing with
      | Some w when not w.merges ->
        let own = declared_name ctx Type dm_owner in
        (own, nspace_wrapper_name ctx w.ref_ ^ "::" ^ own)
      | _ ->
        let own = Pp.string_of_ppcmds (struct_definition_name ctx dm_owner) in
        (own, own)
    in
    let sname = str sname in
    let qual =
      match dm_tparams with
      | [] -> sname
      | tps ->
        sname ++ str "<" ++ pp_list (fun (_, id) -> Id.print id) tps ++ str ">"
    in
    entering_from ctx
      ((if dm_tparams = [] then [] else [Unit_plan.Cpp_resolution.In_template]) @ [Inductive_struct dm_owner])
      (fun ctx ->
        pp_cpp_field ~struct_name:(str own_name) ctx ~mode:(Defined (qual, dm_tparams)) env
          (I.Field.of_out_of_line dm_field) )
  | Merged_struct_members ds ->
    let struct_name =
      str (String.capitalize_ascii (str_global ctx Type ds.ref_))
    in
    entering_from ctx
      ((Unit_plan.Cpp_resolution.In_struct :: (if ds.type_params = [] then [] else [In_template])) @ [Inductive_struct ds.ref_])
      (fun ctx -> pp_cpp_fields_with_vis ~struct_name ctx env ds.fields)
  | Static_assert (Concept_application (class_ref, _, _), None) when Unit_plan.Cpp_names.held_back_concept ctx class_ref ->
    (* The concept is declared after the struct being rendered, because its
       requirements name the struct's own types.  The assertion goes with it
       ({!Leaf_plan.held_back_assertions}). *)
    mt ()
  | Static_assert (e, so) ->
    ( match so with
    | None -> (str "static_assert(" ++ pp_cpp_expr ctx env [] e ++ str ");")
    | Some s ->
      h
        ( str "static_assert("
        ++ pp_cpp_expr ctx env [] e
        ++ str ", \""
        ++ str (I.String_literal.escape s)
        ++ str "\");" ) )
  | Enum {ref_ = name; ctors; _}
    ->
    let struct_name = enum_definition_name ctx name in
    (* Each enumerator with its separator, then its comment on its line. *)
    let last = List.length ctors - 1 in
    let ctors_s =
      prlist_with_sep fnl
        (fun (i, (id, ctor)) -> str "  " ++ Id.print id ++ str (if i < last then "," else "") ++ Docs.enumerator ctx ctor)
        (List.mapi (fun i c -> (i, c)) ctors)
    in
    (* An [enum class] nested in a module struct shadows a global-scope type of
       the same name exactly as a nested struct does, so it is recorded the
       same way -- the standard library's [comparison] is emitted globally and
       a user type spelled [Comparison] inside the struct would otherwise
       capture every unqualified mention of it. *)
    if Base.Probe.checking () then if ctx.in_struct then
      printed_nested_struct (Pp.string_of_ppcmds struct_name) (Global name);
    str "enum class "
    ++ struct_name
    ++ str " {"
    ++ fnl ()
    ++ ctors_s
    ++ fnl ()
    ++ str "};"

(** [d] printed in [env] where the printer is: a declaration written
    outside every tree. *)
let read_cpp_decl ctx env d = pp_cpp_decl ctx env d

(** The name [resolution] gives [key], checked at the position [ctx]
    ({!Unit_plan.Cpp_names.checked}); an unresolved name is an anomaly. *)
let resolved ctx key (resolution : Cpp_ast.resolution) =
  match resolution with Resolved n -> checked ctx key n | Unresolved -> unresolved key

let resolved_module ctx (m : Cpp_ast.module_ref) = resolved ctx (Module m.path) m.name
let resolved_class_concept ctx (c : Cpp_ast.global_ref) = resolved ctx (Class_concept c.global) c.name
let resolved_type_name ctx (g : Cpp_ast.global_ref) = resolved ctx (Global (Type, g.global)) g.name
let resolved_concept ctx (c : Cpp_ast.concept_ref) = resolved ctx (Modtype_concept c.module_type) c.name
(* The name a module declaration declares, as resolved. *)
let pp_declared_module ctx (m : Cpp_ast.declared_module) =
  Base.Cpp_name.pp (resolved ctx (Module_declared m.declares) m.name)

let name_in ctx names frame key = name_from ctx names frame key

(* A module named in a module expression, and its resolution. *)
let pp_module_name ctx (m : Cpp_ast.module_ref) =
  let r = resolved_module ctx m in
  (str (Base.Cpp_name.to_string (resolved ctx (Module_in_expression m.path) m.in_expression)), r)

(* Inside a class template a qualified module is a dependent name: an
   argument is preceded by [typename], and a functor applied is named
   [A::template F]. *)
let pp_application ctx {Cpp_ast.functor_; args} =
  let in_template = ctx.in_template in
  let head =
    match pp_module_name ctx functor_ with
    | _, r when in_template && resolved_is_qualified r -> Base.Cpp_name.pp ~template_keyword:true r
    | head, _ -> head
  in
  let arg m =
    match pp_module_name ctx m with
    | a, r when in_template && resolved_is_qualified r -> str "typename " ++ a
    | a, _ -> a
  in
  head ++ str "<" ++ prlist_with_sep (fun () -> str ", ") arg args ++ str ">"

(** [using Name = Target;] for a module alias, a qualified target inside a
    class template taking [typename]. *)
let pp_module_alias ctx name (target : Cpp_ast.module_expr) =
  let target =
    match target with
    | Module_named m ->
      let r = resolved_module ctx m in
      let named = str (resolved_string r) in
      if ctx.in_template && resolved_is_qualified r then str "typename " ++ named else named
    | Applied a -> pp_application ctx a
  in
  str "using " ++ pp_declared_module ctx name ++ str " = " ++ target ++ str ";"

(* A template head, each name it writes checked where it is printed as the
   rest of the declaration's are ({!resolved}). *)
let pp_template_head ctx template =
  List.iter
    (function
      | Cpp_ast.Typename (Type_variable _) -> ()
      | Typename (Module_parameter m) -> ignore (resolved_module ctx m)
      | Constrained {concept; args; param} ->
        ignore (resolved_concept ctx concept);
        List.iter (fun m -> ignore (resolved_module ctx m)) (args @ [param]) )
    template;
  Cpp_ast.pp_template_head template

(** A functor alias: an alias template applying [functor_] to its own
    module parameters [params]. *)
let pp_functor_alias ctx name functor_ params =
  pp_template_head ctx (List.map fst params)
  ++ str "using " ++ pp_declared_module ctx name ++ str " = "
  ++ str (resolved_string (resolved_module ctx functor_))
  ++ str "<"
    ++ prlist_with_sep (fun () -> str ", ") (fun (_, m) -> Base.Cpp_name.pp (resolved_module ctx m)) params ++ str ">;"

(* The base is written inside the functor's template; a base specifier
   names a type, so a dependent one takes no [typename]. *)
let pp_derived_functor ctx template name (base : Cpp_ast.module_expr) =
  let inside = {ctx with in_struct = true; in_template = true} in
  let base = match base with Module_named m -> fst (pp_module_name inside m) | Applied a -> pp_application inside a in
  pp_template_head ctx template ++ str "struct " ++ pp_declared_module ctx name ++ str " : " ++ base ++ str " {};"

(* The declaration of a synthesised template, its body written where it is
   declared, which is where it is printed, a holder's parameters as planned
   ({!Unit_plan.Cpp_state.holder_parameter}). *)
let pp_synthesised ctx (s : Cpp_ast.synthesised) =
  let body = Pp.string_of_ppcmds (pp_cpp_type ctx false s.vars s.body) in
  if Base.Probe.checking () && not (String.equal body s.planned) then
    Base.Probe.violation "constructor aliases"
      (str "the template " ++ str s.name ++ str " is declared with the body " ++ str body ++ str ", planned as "
     ++ str s.planned );
  match s.holder with
  | None ->
    str "template <typename " ++ str ctor_alias_tvar ++ str "> using " ++ str s.name ++ str " = " ++ str body ++ str ";"
  | Some params ->
    (if Base.Probe.checking () then
       let names = identifier_tokens body in
       let rec read i =
         let f = Base.Generated_name.indexed "F" i and p = Base.Generated_name.indexed "P" i in
         if List.mem (Id.to_string f) names then Cpp_ast.Constructor_parameter f :: read (i + 1)
         else if List.mem (Id.to_string p) names then Cpp_ast.Type_parameter p :: read (i + 1)
         else []
       in
       if read 0 <> params then
         Base.Probe.violation "holder parameters"
           (str "the holder " ++ str s.name ++ str " writes other parameters in its body than were planned for it"));
    let param : Cpp_ast.holder_parameter -> _ = function
      | Constructor_parameter f -> str "template <typename> class " ++ Id.print f
      | Type_parameter p -> str "typename " ++ Id.print p
    in
    str "template <"
    ++ prlist_with_sep (fun () -> str ", ") param params
    ++ str "> struct " ++ str s.name ++ str " { template <typename " ++ str ctor_alias_tvar
      ++ str "> using c = " ++ str body
    ++ str "; };"

(** Print a declaration {!Cpp_ast} left unprinted, in the context of the
    names and type-constructor plan recorded for it. *)
let print_unprinted ctx ~modtype_concept ~assertion (u : Cpp_ast.unprinted) =
  let ctx =
    { ctx with
      names = Names_resolved u.names;
      tyctors = Planned (Option.default [] u.tyctors) }
  in
  match u.declaration with
  | Modtype_concept {path; params; concept} -> modtype_concept ctx ~names:u.names ~params path concept
  | Assertion a -> assertion ctx a
  | Module_alias {name; target} -> pp_module_alias ctx name target
  | Functor_alias {name; functor_; params} -> pp_functor_alias ctx name functor_ params
  | Derived_functor {template; name; base} -> pp_derived_functor ctx template name base
  | Forward_declaration {env; defined} -> pp_forward_declaration ctx env defined
  | Synthesised_template s -> pp_synthesised ctx s
  | Declaration {env; decl} | Absorbed {env; decl} -> pp_cpp_decl ctx env decl
  | Fields {vars; fields; _} ->
    prlist_with_sep fnl
      (fun (name, ty) -> pp_cpp_type ctx false vars ty ++ spc () ++ str name ++ str ";") fields ++ fnl ()
  | Global_alias a ->
    let tparams, name =
      match a with
      | Alias_of_type {target; definition; tparams} ->
        (tparams, Base.Cpp_name.pp (resolved ctx (Definition (definition, target.global)) target.name))
      | Alias_of_module m -> ([], Unit_plan.Cpp_names.module_struct_name_of (resolved_module ctx m))
    in
    let args =
      if tparams = [] then mt () else
        str "<" ++ prlist_with_sep (fun () -> str ", ") (fun (_, v) -> Id.print v) tparams ++ str ">"
    in
    pp_template_header ctx tparams ++ str "using " ++ name ++ str " = ::" ++ name ++ args ++ str ";"

let cut2 = Cpp_ast.cut2

let pp_cpp_type_at ctx par vl t = pp_cpp_type ctx par vl t

(* The type printer's entry for a type written outside every declaration of
   the tree, at the start of the header of the unit [u]. *)
let pp_cpp_type ?lead u plans par vl t = pp_cpp_type ?lead (file_start u plans Base.Common.Intf) par vl t
