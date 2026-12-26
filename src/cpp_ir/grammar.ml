(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** CppIR: the structured C++ program.  Lowering builds it from Core and
    ControlIR (the [Translation_*] modules, {!Control_to_cpp.Lower}) at the
    [lowered] phase; CppIR finishing ({!Cpp_passes.Pipeline}) rewrites it until it
    owes nothing, and restates it at the [resolved] phase ({!Resolve}, which
    no module but {!Cpp_passes.Pipeline} calls).  Names
    are resolved and declarations scheduled only after that, when
    {!Emit.Leaf_plan} and {!Unit_plan.Cpp_resolution} turn it into {!Cpp_ast}.

    Every family is phase-indexed.  A [lowered] program may still owe
    decisions that resolution makes -- a type with no C++ spelling yet, a
    callable parameter whose constraint is unsettled, a lambda whose capture
    is not written, a definition not yet known to be [constexpr] or not, a
    mapping's block not yet instantiated.  Those forms exist only at
    [lowered]: a [resolved] value cannot hold one, and a match over one need
    not mention them.  Forms resolution introduces (a method call, an
    instantiated mapping, a tolerant cast) exist at both phases, since the
    passes that introduce them run between the two.

    The families are mutually recursive -- a type names a value argument, an
    expression names a type -- so they are defined here together, as
    recursive modules holding only types; each family's own file
    ([Cpp_ir.Type], [Cpp_ir.Expr], ...) re-exports it under its final
    name. *)

open Names

(** The phase of a program that may still owe resolution a decision. *)
type lowered = Lowered_phase

(** The phase of a program that owes resolution nothing. *)
type resolved = Resolved_phase

module rec Type_variable : sig
  (** A C++ type variable. *)
  type t =
    | Index of int * Id.t option
        (** The [i]th (from 1) type variable of the enclosing declaration's
            parameter list, with its parameter's name where that is known. *)
    | Named of Id.t
        (** A type variable known only by the name a template header
            declares it under: a lambda's own [_T1], a method's [_A0]. *)
end =
  Type_variable

and Erased_kind : sig
  (** What an erased position removed. *)
  type t =
    | Type
    | Proof
    | Implicit  (** an argument extraction declared implicit *)
end =
  Erased_kind

and Variant_storage : sig
  (** Where an inductive's alternatives live: inline in the value, or in a
      counted block the value points at. *)
  type t =
    | Inline
    | Shared
end =
  Variant_storage

and Reference_kind : sig
  (** [T&], or the forwarding reference [T&&] a deduced parameter takes. *)
  type t =
    | Lvalue
    | Forwarding
end =
  Reference_kind

and Param_mode : sig
  (** Whether the callee owns what a parameter holds: [Owned], the caller
      moving or copying its argument in; [Borrowed], the caller keeping it;
      [Forwarded], a callable the head deduces, taken as the caller has
      it. *)
  type ownership =
    | Owned
    | Borrowed
    | Forwarded

  (** The physical form a parameter is declared in, over the type of the
      value it stands for: [T], [const T] (a lifted helper's), [const T &],
      the [T &&] a deduced callable is, or a mutable [T &].  No parameter is
      planned [By_reference] yet: only a declaration read back has it
      ({!Cpp_ir.Param_mode.spelled}).  [By_view] is a typed mapping's read
      or writable view of the value, by value: declared at
      the view type, not the value's, and given its argument through the
      mapping's declared conversion ({!Cpp_passes.View_args}). *)
  type form =
    | By_value
    | By_const_value
    | By_const_reference
    | By_forwarding_reference
    | By_reference
    | By_view of view * GlobRef.t  (** the view, of the mapped type headed so *)

  (** A typed mapping's read view or writable view. *)
  and view =
    | Read_view
    | Write_view

  (** What the parameter is to its body: a value, or the receiver a loop
      over a method is entered with, [_self], a pointer to the object the
      method runs on rather than a value borrowed through one. *)
  type role =
    | Value
    | Receiver

  (** How a parameter is passed: a decision recorded where it is made, read
      wherever it matters, its declared type ({!Type.t}) only the spelling of
      it. *)
  type t = {
    ownership : ownership;
    form : form;
    role : role;
    invalidates_views : bool;
        (** whether the callee may invalidate a view of its argument
            (replace it, or resize what it holds), so that a
            caller may not pass a view of the same value beside it *)
  }
end =
  Param_mode

and Type : sig
  (** A C++ type. *)
  type _ t =
    | Variable : Type_variable.t -> 'p t
    | Instance : Id.t * GlobRef.t -> 'p t
        (** A type-class instance template parameter and the class
            constraining it. *)
    | Promoted_member : Id.t -> 'p t
        (** A [Type]-valued type-class field lifted to an associated type. *)
    | Named : Id.t * 'p t list -> 'p t
        (** A local type identifier, for nested structs. *)
    | External : string * 'p t list -> 'p t
        (** A type named verbatim and never struct-qualified: a type from an
            included header, a builtin scalar, a struct local to a body. *)
    | Entity_application : GlobRef.t * 'p t list * 'p Expr.t list -> 'p t
        (** A global type applied to type and value arguments. *)
    | Function : 'p t list * 'p t -> 'p t
        (** A callable's type, written [crane::fn<R(Args...)>]. *)
    | Const : 'p t -> 'p t
    | In_namespace : GlobRef.t * 'p t -> 'p t
        (** A type qualified by the struct or namespace of the inductive
            [r] names; [In_namespace (r, Entity_application (r, ...))] is
            the inductive's own type. *)
    | Member : 'p t * Id.t -> 'p t  (** [typename Base<T>::nested] *)
    | Apply : 'p t * 'p t list -> 'p t  (** An alias template applied. *)
    | Reference : Reference_kind.t * 'p t -> 'p t
    | Erased : Erased_kind.t -> 'p t
        (** A position erasure removed, written as the erased box
            [crane::obj]. *)
    | Pointer : 'p t -> 'p t
    | Variant : Variant_storage.t * 'p t list -> 'p t
        (** [std::variant<...>], or [crane::shared_variant<...>] when the
            alternatives live in a counted block. *)
    | Shared_pointer : 'p t -> 'p t
        (** The unit's counted pointer: [std::shared_ptr], or the pointer
            the unit's library and pointer flavor choose instead. *)
    | Void : 'p t
    | Any : 'p t
        (** The erased box [crane::obj], holding a value that is boxed.
            Comments call it [std::any], the type whose interface it keeps. *)
    | Type_constructor : 'p t -> 'p t
        (** A type constructor named but not applied, at a template template
            argument. *)
    | Carrier_parameter : 'p t
        (** The parameter of the alias template a carrier abstraction
            introduces, standing where the carrier's argument goes. *)
    | Auto : 'p t
    | Polymorphic_callable : 'p t list -> 'p t
        (** A value of a quantified type ({!Core.Type.Forall}): a generic
            lambda, or a callable deduced as one.  It has no spelling of its
            own: a parameter of it is a deduced [F &&], anything else
            [auto].  It carries the types its quantifier names besides its
            own variable, which no argument deduces: a declaration taking it
            declares their variables and every call writes them, as it does
            for a type inside [std::type_identity_t]. *)
    | Decay : 'p t -> 'p t  (** [std::decay_t<T>] *)
    | Non_deduced : 'p t -> 'p t  (** [std::type_identity_t<T>] *)
    | Rebind : 'p t * 'p t -> 'p t  (** [crane::rebind_t<F, X>] *)
    | Type_of : 'p Expr.t -> 'p t  (** [decltype(e)], undecayed *)
    | Decltype_auto : 'p t  (** [decltype(auto)] *)
    | Foreign : 'p Foreign.t -> 'p t
        (** An inline mapping's type template instantiated at its use. *)
    | Obligation : Representation_obligation.t -> lowered t
        (** A type resolution has still to decide: one with no C++ type
            determined ({!Representation_obligation.Unresolved_type}), or one
            whose representation is unknown here
            ({!Representation_obligation.Opaque_type}). *)
end =
  Type

and Type_test : sig
  (** A compile-time question about types. *)
  type 'p t = Convertible of 'p Type.t * 'p Type.t
end =
  Type_test

and Precondition : sig
  (** A precondition carried over from a Rocq annotation. *)
  type t =
    | Checked of string  (** a C++ predicate, checked at run time *)
    | Stated of string  (** a statement C++ cannot spell, only written *)
end =
  Precondition

and Binary_operator : sig
  (** A binary operator: [==], [!=], [&&], [||], [=], and the arithmetic,
      relational, bitwise and shift operators an operation mapping's
      structured body applies. *)
  type t =
    | Equal
    | Not_equal
    | And
    | Or
    | Assign  (** [=] in expression position *)
    | Add
    | Subtract
    | Multiply
    | Divide
    | Modulo
    | Less
    | Less_equal
    | Greater
    | Greater_equal
    | Bit_and
    | Bit_or
    | Bit_xor
    | Shift_left
    | Shift_right
end =
  Binary_operator

and Unpacking : sig
  (** What the names of a structured binding name. *)
  type 'p t =
    | Borrowed  (** [const auto& [xs...] = e;]: the members of [e] *)
    | Owned of 'p Type.t list
        (** [auto [xs...] = e;]: the members of a copy of [e], moved from
            [e] where [e] is an rvalue, at their types, one per name *)
end =
  Unpacking

and Unary_operator : sig
  (** A unary operator: [!], [&] taking an address, [-] negating, [~], and
      the prefix [++] and [--] that step a variable, written as a statement
      ({!Cpp_passes.Increments}). *)
  type t =
    | Not
    | Address_of
    | Negate
    | Bit_not
    | Increment
    | Decrement
end =
  Unary_operator

and Integer_type : sig
  (** A C++ integer type an operation mapping's structured body names
      ({!Integer_type}): the fixed-width types of [<cstdint>], [std::size_t],
      [char] and [unsigned char]. *)
  type t =
    | I8
    | I16
    | I32
    | I64
    | U8
    | U16
    | U32
    | U64
    | Size
    | Char
    | Uchar
end =
  Integer_type

and Integer_conversion : sig
  (** How a value is converted to an integer (or enumeration) type. *)
  type t =
    | Exact  (** the mapping asserts the value is preserved *)
    | Wrap  (** modulo two to the target's width *)
    | Saturate  (** clamped to the target's range, [crane::saturating_cast] *)
    | To_enum  (** to an enumeration *)
end =
  Integer_conversion

and Allocation : sig
  (** Where an allocation's storage comes from. *)
  type t =
    | Heap  (** the unit's [make_shared] *)
    | Arena_scoped
        (** the runtime's scoped-arena factory, a heap allocation when no
            arena scope is open *)
    | Reusing  (** Perceus reuse of a uniquely owned cell *)
end =
  Allocation

and Erase_shape : sig
  (** The erased representation a callable is adapted to. *)
  type 'p t =
    | Boxed_whole
        (** boxed whole as one curried callable from box to box, since a box
            is opened one argument at a time ({!Expr.Erased_call}) *)
    | At_signature of 'p Type.t
        (** stored under a slot declaring its own signature: every argument
            erased, the result erased or the given concrete type *)
end =
  Erase_shape

and Arrows : sig
  (** How a callable takes its arguments: [groups] in call order, each group
      one C++ call, never empty ([[[]]] for a nullary callable).  The flat
      [crane::fn<R(A, B)>] is [[[A; B]]]; its curried spelling is
      [[[A]; [B]]]. *)
  type 'p t = {
    groups : 'p Type.t list list;
    result : 'p Type.t;
  }
end =
  Arrows

and Deduction : sig
  (** Why only C++ knows the type of an expression: a closed list of honest
      admissions. *)
  type t =
    | Foreign_text
        (** C++ text from a user template, or performing an action of an
            abstract carrier, whose instance says what it answers *)
    | Runtime_helper of Crane_rt.helper  (** a runtime helper, named *)
    | Generic_lambda  (** a polymorphic function object *)
    | Requirement  (** a requires expression's subject or constraint *)
    | Untranslated
        (** a term Core infers no type for, or one lowering cannot convert *)
    | Unannotated
        (** a node lowering built without stating its type (a variable read,
            a member, a call without its yield), which its reader decides
            from Core (an adapter keeping its own test) or takes as C++
            deduces it (a join) *)
end =
  Deduction

and Value_type : sig
  (** The type of a lowered expression: what lowering synthesised for it,
      which [Type.t] alone cannot say for a closure, a function's name, or
      an abort. *)
  type 'p t =
    | Typed of 'p Type.t  (** exactly this nameable type *)
    | Closure of 'p Arrows.t  (** a lambda's own, unnameable, type *)
    | Function_name of GlobRef.t * 'p Arrows.t
        (** a global function named as a value, grouped as it is declared *)
    | Never  (** an abort: fits every slot *)
    | Deduced of Deduction.t
end =
  Value_type

and Slot_type : sig
  (** What a position asks of the value put in it. *)
  type _ t =
    | Exactly : 'p Type.t -> 'p t
        (** a declared type: a parameter's value type, a variable, a field,
            a loop variable, a frame field, a return type; [Any] where the
            slot is erased *)
    | Template_parameter : 'p Type.t option -> 'p t
        (** a type C++ deduces (an inline mapping's [auto], a callee's own
            type variable), with its instantiation, curried, where it is
            spellable *)
    | Forwarded : 'p t  (** a forwarding reference [F&&] *)
    | View : Param_mode.view * GlobRef.t -> 'p t
        (** a typed mapping's view of the type headed so *)
    | Free : 'p t  (** an [auto] variable, or a discarded value *)
    | Join : lowered t
        (** the return type of the lambda being lowered, which C++ deduces or
            lowering decides from the values it returns (the join) *)
end =
  Slot_type

and Arrow_site : sig
  (** The site a function type stands at, which decides how its chain of
      arrows is spelled: flat where a declaration writes it
      ([crane::fn<R(A, B)>]) and where a type variable stands for it (the
      variable is instantiated as the values of its type are spelled);
      curried throughout ([crane::fn<crane::fn<R(B)>(A)>]), as a
      higher-kinded carrier is applied and as two groupings are compared;
      or the first [n] parameters a declaration wrote as one group and the
      rest as the next.  [Declared_at 0] is [Declared]. *)
  type t = Declared | Through_tvar | Declared_at of int
end =
  Arrow_site

and Coercion : sig
  (** What a value's type and its slot's call for, as {!Core_to_cpp.Coerce}
      decides it from the two types alone. *)
  type 'p decision =
    | Regroup of 'p Arrows.t * 'p Arrows.t
        (** a callable taken at one grouping, called at another *)
    | Name of 'p Type.t option
        (** a closure or a function name given a nameable type
            ([crane::fn]), at a template parameter *)
    | Eta of {
        declared : 'p Arrows.t;
        into : 'p Arrows.t;
      }  (** a global function eta-expanded to another grouping *)
    | Box of 'p Erase_shape.t option
    | Deep_box  (** a list boxed element by element *)
    | Unbox of 'p Unbox.t
    | Erase of 'p Erase_shape.t
    | Recover of 'p Arrows.t * 'p Arrows.t
        (** a callable with an erased codomain read at a concrete one *)
    | Convert of 'p Type.t
    | Container_cast of 'p Type.t * bool
    | Then of 'p decision * 'p decision  (** the first, then the second *)

  (** How a value is adapted to its slot, with everything its expansion
      ({!Cpp_passes.Coercions.expand}) reads: the expansion is a function of
      the plan and the value alone.  Each adapter keeps the parameter prefix
      it is written with. *)
  type 'p plan =
    | Regroup_curried of 'p Type.t * 'p Type.t
        (** a callable of the first type applied group by group inside an
            adapter of the second, which takes more at once ([_rg]) *)
    | Nest of 'p Type.t option
        (** a closure built for a slot, its parameters nested as the given
            function type groups them *)
    | Eta_short of {
        domain : 'p Type.t list;
        arity : int;
      }
        (** a lambda taking [arity] of its slot's parameters, [domain],
            applied to the rest of them by an adapter ([_ee]) *)
    | Eta_global of {
        declared : 'p Type.t option;
        into : 'p Type.t option;
        site : Arrow_site.t;
        exact : bool;
      }
        (** a function name, declared at [declared] and called at the
            grouping [site] spells, eta-expanded to the slot's grouping
            ([_ec]); [exact] keeps an erased callable parameter at its
            signature *)
    | Name_closure  (** a lambda given its [crane::fn] type *)
    | Name_at of 'p Type.t option
        (** a callable named at the given type where spellable, else at the
            [crane::fn] it deduces *)
    | Erase_as of 'p Erase_shape.t
    | Convert_to of 'p Type.t  (** a converting construction ({!Expr.Convert}) *)
    | Represent of 'p Type.t * 'p Type.t
        (** a value of the first type at the second, which differs from it in
            its pointer dimension or its elements *)
    | Box_value of 'p Type.t * bool
        (** a value put in the box the type names ([Any]), a callable
            erased whole first, at the box's instantiation, where [true];
            one boxed already is left alone *)
    | Recover_box of {
        into : 'p Type.t;
        lambda : ('p Type.t * 'p plan option) option;
      }
        (** a boxed value read at [into], unless cast already; a lambda's
            returns read at its codomain by the plan given instead *)
    | Recover_call of {
        domain : 'p Type.t list;
        args : 'p plan option list;
        result : 'p plan option;
      }
        (** a callable with an erased codomain called through an adapter
            taking [domain] ([_ue]), each argument and the result adapted
            as given *)
    | Box_list_deep
        (** a list at a concrete element boxed at every level
            ([crane_deep_box]) *)
    | Recast_carrier of 'p Type.t
        (** a carrier at the erased element converted elementwise to the
            given one ({!Expr.Container_cast}) *)
    | Cast_box of {
        into : 'p Type.t;
        tolerant : bool;
      }
        (** a boxed value read at [into] as the site knows it is boxed
            ({!Cpp_passes.Erasure.unbox}, [tolerant]:
            {!Cpp_passes.Erasure.unbox_tolerant}): no list shape; [into]
            is not written as a box *)
    | Moving of Id.t * 'p plan
        (** the adapter the plan builds, holding the variable it reads by
            move *)

  (** A coercion: the value's type, the slot's, and the plan between them. *)
  type 'p t = {
    from : 'p Value_type.t;
    into : 'p Slot_type.t;
    plan : 'p plan;
  }
end =
  Coercion

and Access : sig
  (** How a member name attaches to the object in front of it. *)
  type t =
    | Dot
    | Arrow
end =
  Access

and Call : sig
  (** A reference to a structured body prepared for this declaration. *)
  type _ preparation = Prepared_operation : int -> lowered preparation

  (** What lowering knew about a call. *)
  type 'p signature = {
    yields : 'p Value_type.t;
        (** what the call yields: a type C++ deduces, with the reason,
            where lowering states none *)
    params : 'p params;
    constructs : GlobRef.t option;
        (** the constructor a factory call builds *)
    occurrence : Core.Occurrence.t option;
        (** the Core call the call is made of *)
    preparation : 'p preparation option;
  }

  (** The callee's parameter types, aligned with the arguments. *)
  and 'p params =
    | Types of 'p Type.t list
    | Unknown
end =
  Call

and Written_capture : sig
  (** A lambda's capture as written. *)
  type t =
    | Nothing  (** [\[\]] *)
    | By_reference  (** [\[&\]] *)
    | By_copy of {
        this : bool;
        moved : Id.t list;
        copied : Id.t list;
        once : bool;
      }
        (** [\[=\]], with [this], the moved variables and the [copied] ones,
            each copied into a capture of its own ([x = x]) rather than
            implicitly: a variable [const] where the lambda is written, which
            [\[=\]] would hold [const], so that every move of the closure --
            into the [crane::fn] or the suspension that keeps it -- would copy
            it; [once]: it is
            called at most once -- a suspension's thunk -- so it is
            [mutable], and a move its body makes out of what it holds takes
            the value rather than copying it *)
end =
  Written_capture

and Capture : sig
  (** How a lambda holds what it names from its scope. *)
  type _ t =
    | Runs_in_place : lowered t
        (** It runs where it is written and borrows its scope; what it
            writes between the brackets is not yet decided. *)
    | Stored : lowered t
        (** It may outlive its scope and holds copies; what it writes is not
            yet decided. *)
    | Written : Written_capture.t -> 'p t
end =
  Capture

and Local_fixpoint : sig
  (** How the lambda of a local fixpoint is encoded. *)
  type encoding =
    | Self_passing of Id.t list
        (** It calls its group's members through these parameters, one per
            member, in the group's order: the knot its encoding ties. *)
    | Knot  (** It ties that knot for the fixpoint's callers, who call it. *)
    | Lowered
        (** Its control is lowered (a loop, or a machine with a stack of its
            own) and it calls itself through nothing. *)

  (** The local fixpoint whose body a lambda is. *)
  type t = {
    binder : Id.t;  (** the binder it binds in its definition *)
    name : Id.t;  (** the name it is called by in C++ *)
    member : Core.Occurrence.t * int;
        (** the Core fixpoint it lowers, by the fixpoint's occurrence, and
            the index of its function among the fixpoint's *)
    captured : (Id.t * Core.Binder.t) list;
        (** the Core binder each local of the enclosing scope its Core
            fixpoint reads stands for, by the local's name *)
    encoding : encoding;
    control : Control_ir.Outcome.t;
        (** what control lowering made of the fixpoint: lowered to its
            loop, kept for a machine that may adopt it, or why it is left
            as generated.  A machine adopting it keeps it ({!Lowered}
            encoding, the outcome unchanged). *)
  }
end =
  Local_fixpoint

and Lambda : sig
  (** A lambda expression.  Its parameters are in source order. *)
  type 'p t = {
    params : ('p Type.t * Id.t option) list;
    type_params : Id.t list;
        (** template parameters of a polymorphic function object,
            [[]<typename X>(...)]; empty for an ordinary lambda *)
    return_type : 'p Type.t option;
    body : 'p Stmt.t list;
    capture : 'p Capture.t;
    moved : Id.t list;  (** what a stored lambda takes by move *)
    binders : (Id.t * Core.Binder.t) list;
        (** the Core binder each parameter stands for, by the parameter's
            name, where the lambda is the body of a Core function *)
    modes : (Id.t * Param_mode.t) list;
        (** how each parameter is passed, by the parameter's name, where
            the lambda records it: a local fixpoint's, its self-parameters
            aside *)
    fixpoint : Local_fixpoint.t option;
        (** the local fixpoint whose body this lambda is *)
  }
end =
  Lambda

and Method_call : sig
  (** A call of a function emitted as a member of its receiver's struct. *)
  type 'p t = {
    method_ : GlobRef.t;
    access : Access.t;
    receiver : 'p Expr.t;
    type_args : 'p Type.t list;
    args : 'p Expr.t list;
  }
end =
  Method_call

and Method_value : sig
  (** Such a function named as a value: a lambda calling it on its
      receiver. *)
  type 'p t = {
    method_ : GlobRef.t;
    access : Access.t;
    receiver : int;  (** the receiver's position among [params] *)
    params : 'p Type.t option list;
    type_args : 'p Type.t list;
  }
end =
  Method_value

and Projection : sig
  (** A record projection applied to its record, and to the rest of its
      arguments. *)
  type 'p t = {
    projection : GlobRef.t;
    record : 'p Expr.t;
    args : 'p Expr.t list;
  }
end =
  Projection

and Unbox : sig
  (** How a boxed value is read back. *)
  type 'p t =
    | To of 'p Type.t  (** [crane::any_cast<T>(e)] *)
    | Or_keep of 'p Type.t
        (** cast to [T], unless [T] is itself the erased box, in which case
            the value as it is; C++ decides at instantiation *)
    | List of 'p Type.t * 'p Type.t
        (** the list, and its flat instantiation: the flat list cast out of
            the box, converted to the list type *)
end =
  Unbox

and Numeral : sig
  (** A numeral's value and how it is spelled. *)
  type t = {
    value : Z.t;
    text : string;
    bare : string option;
        (** the spelling where the type the numeral is converted to is
            stated and is its own, where its mapping offers one for this
            value: an [int] literal's digits.  Chosen, or not, once
            ({!Cpp_passes.Contextual_spelling}), after which it is [None]. *)
  }
end =
  Numeral

and Literal : sig
  (** A literal value. *)
  type t =
    | String of Pstring.t  (** a Rocq string: the canonical string object *)
    | Characters of Pstring.t
        (** the C++ string literal itself, a character array, as a view is
            constructed from it *)
    | Uint63 of Uint63.t
    | Float of Float64.t
    | Bool of bool
    | Int of int
    | Null_pointer
    | Integer of Integer_type.t * Z.t
        (** an integer of exactly this type, its value in its range *)
end =
  Literal

and Aggregate : sig
  (** The aggregate initialisation of a struct value, [S<A>{args}].  The two
      ways differ in what names the struct:
      {ul
      {- an {!Expr.Aggregate} names a record struct by its global;}
      {- an {!Expr.Local_aggregate} names a struct by a local identifier, as
         a constructor struct nested in its inductive's is named.}} *)
  type ('name, 'p) t = {
    struct_ : 'name;
    type_args : 'p Type.t list;
    values : 'p Expr.t list;
  }
end =
  Aggregate

and Requires : sig
  (** A requires expression. *)
  type 'p t = {
    params : ('p Type.t * Id.t) list;
    constraints : ('p Expr.t * 'p Expr.t) list;
        (** each expression with the constraint on it *)
    type_requirements : 'p Type.t list;
  }
end =
  Requires

and Expr : sig
  (** A C++ expression. *)
  type _ t =
    | Local : Id.t -> 'p t
    | Entity : GlobRef.t * 'p Type.t list * 'p Foreign.custom option -> 'p t
        (** a global named as a value, with its explicit template arguments
            and, where it is mapped, its custom extraction metadata *)
    | Own_member : GlobRef.t * 'p Type.t list -> 'p t
        (** a member of the struct the definition holding it is a member
            of, which nothing in scope there hides, named as a value by its
            own name, with its explicit template arguments: [f<Ts...>] *)
    | Call : 'p Call.signature * 'p t * 'p t list -> 'p t
        (** what lowering knew about the call, the callee, and its arguments
            in source order *)
    | Converting_construct : 'p Type.t * 'p t list -> 'p t
        (** [T(args)], a converting constructor call *)
    | Box : 'p Type.t * 'p t -> 'p t
        (** a value put into the erased box, at the erased type the box is
            written as.  Printed as the converting constructor it is, but a
            form of its own so that recognising a box is a pattern rather
            than a question about a type.  A box is never boxed again: the
            builders re-box the value inside instead. *)
    | Dereference : 'p t -> 'p t
    | Move : 'p t -> 'p t
    | Forward : 'p Type.t * 'p t -> 'p t  (** [std::forward<T>(e)] *)
    | Lambda : 'p Lambda.t -> 'p t
    | Suspend : lowered Type.t * lowered t -> lowered t
        (** a coinductive value with its constructor suspended in a thunk,
            written by resolution as its type's [lazy_] factory applied to
            the thunk *)
    | Coerce : lowered Coercion.t * lowered t -> lowered t
        (** a value adapted to the slot it is put in, as {!Coercion.plan}
            says; expanded by finishing *)
    | Allocate : Allocation.t * 'p Type.t -> 'p t
        (** the allocating factory for [T], unapplied; a [Call] supplies
            the constructor arguments *)
    | Aggregate : (GlobRef.t, 'p) Aggregate.t -> 'p t
    | Local_aggregate : (Id.t, 'p) Aggregate.t -> 'p t
    | Member : 'p t * Id.t -> 'p t  (** [e.x], a member named by identifier *)
    | Project : 'p t * GlobRef.t * 'p Type.t option -> 'p t
        (** a record field read through its projection *)
    | Literal : Literal.t -> 'p t
    | Persistent_array : 'p t array * 'p t -> 'p t
        (** a persistent array literal: its elements and its default *)
    | Requires : 'p Requires.t -> 'p t
    | Concept_application : GlobRef.t * GlobRef.t * 'p Type.t list -> 'p t
        (** [C<S, Args...>], a concept applied to a named subject and
            further type arguments: a boolean expression, not a type *)
    | This : 'p t
    | Shared_from_this : 'p Type.t -> 'p t
        (** [this] as a counted pointer to [T], for a method returning its
            receiver *)
    | Access : Access.t * 'p t * Id.t -> 'p t  (** [e.x] or [e->x] *)
    | Access_call : Access.t * 'p t * Id.t * 'p t list -> 'p t
        (** [e.m(args)] or [e->m(args)] *)
    | Method_call : 'p Method_call.t -> 'p t
    | Method_value : 'p Method_value.t -> 'p t
    | Projection : 'p Projection.t -> 'p t
    | Projection_value : GlobRef.t -> 'p t
        (** a record projection named as a value *)
    | Scope : 'p t * Id.t * 'p Type.t list -> 'p t
        (** [e::x], or [e::template x<Ts...>] when there are type
            arguments *)
    | Type_member : 'p Type.t * Id.t -> 'p t
        (** [T::x], a member of a type in value position *)
    | Convertible_to : 'p Type.t -> 'p t
        (** [std::convertible_to<T>], a requires expression's constraint *)
    | Abort : string * 'p Type.t -> 'p t
        (** never returns: throws the message.  The type is what the
            expression yields, so no consumer has to guess one *)
    | Enum_value : GlobRef.t * Id.t -> 'p t  (** [Enum::Constructor] *)
    | In_place : 'p t  (** [std::in_place] *)
    | In_place_index : int -> 'p t  (** [std::in_place_index<i>] *)
    | Braced : 'p t list -> 'p t  (** a braced initialiser, [{a, b}] *)
    | List_literal : GlobRef.t * 'p t * 'p Type.t option * 'p t list -> 'p t
        (** [T::of({a, b})]: a value of the list-shaped inductive, the
            global ({!Core_plan.List_shape}), built by its list factory, the
            callee, from its elements in the order its constructors are
            written; and the type the factory takes each element at, where
            it is known *)
    | Variant_get : 'p Type.t * 'p t option -> 'p t
        (** [std::get<T>(e)], or bare [std::get<T>] with no operand *)
    | Holds_alternative : 'p Type.t -> 'p t
        (** bare [std::holds_alternative<T>], applied by a [Call] *)
    | Declval : 'p Type.t -> 'p t  (** [std::declval<T>()] *)
    | Type_tag : 'p Type.t -> 'p t
        (** [std::type_identity<T>{}]: the tag that tells a generic lambda
            the type its quantified variable is instantiated at
            ({!Core.Instantiation.Tagged}) *)
    | Baked_value : 'p Type.t * string -> 'p t
        (** [crane::bake::read<T>(image)]: a constant of type [T] read back
            from the image [Crane Bake] wrote for it, named by the string *)
    | Type_name : 'p Type.t -> 'p t
        (** a type written where an expression token stands, such as a
            dependent nested struct's [typename T::Nested] *)
    | Numeral : GlobRef.t * Numeral.t -> 'p t
        (** a numeral of an inductive with a numeral format *)
    | Foreign_text : string -> 'p t
        (** C++ text from a user-supplied extraction template, whose type
            nothing knows. *)
    | Runtime : Crane_rt.helper -> 'p t
        (** a helper of Crane's runtime, named *)
    | Binary : Binary_operator.t * 'p t * 'p t -> 'p t
    | Conditional : 'p t * 'p t * 'p t -> 'p t  (** [c ? a : b] *)
    | Unary : Unary_operator.t * 'p t -> 'p t
    | Any_cast : 'p Type.t * 'p t -> 'p t
        (** a boxed value read at [T], a shape known exactly here *)
    | Tolerant_any_cast : 'p Type.t * 'p t -> 'p t
        (** a recovery through [crane_any_cast<T>(e)], which can adapt a
            stored callable or defer the payload check until instantiation *)
    | Unbox : 'p Unbox.t * 'p t -> 'p t
        (** a value read back out of the box it is stored in, as
            resolution decided from the binders' types *)
    | Convert : 'p Type.t * 'p t -> 'p t
        (** [crane_convert<T>(e)]: a value read at another instantiation of
            its own type.  Not every type has a converting constructor for
            it ([std::pair]'s asks each component to be constructible from
            the other's, which an erased one is not), so the helper takes
            the value apart and rebuilds it. *)
    | Erase_callable : 'p Erase_shape.t * 'p t -> 'p t
        (** a concrete callable adapted to an erased representation
            ([crane_erase_fn], or [crane_erase_global] for a global) *)
    | Erased_call : 'p t * 'p t -> 'p t
        (** a callable whose representation was erased, recovered at the
            one signature {!Erase_shape.Boxed_whole} stores it under and
            applied to one argument.  Nothing about a boxed callable says
            how many arguments it takes, so several arguments are a chain of
            these. *)
    | Tolerant_call : 'p t * 'p t list -> 'p t
        (** [crane_call_erased(f, args...)]: a callable whose parameter
            types are known only once C++ instantiates the enclosing
            template, applied to arguments in source order *)
    | Function_value : 'p t -> 'p t
        (** [crane::fn(e)]: a callable given a nameable type by CTAD.  A
            closure's own type cannot be spelled, so it cannot agree with
            another occurrence of the same template parameter; wrapping it
            lets template argument deduction succeed. *)
    | Container_cast : 'p Type.t * 'p t * bool -> 'p t
        (** [crane_container_cast<T>(e)]: an erased-element sequence
            container converted to a concrete-element one by casting each
            element, for a container type with no element-converting
            constructor.  The flag suppresses element boxing in [T]: set when
            the callee is generic over the element, so [T] must match its
            unboxed declaration rather than this site's element type. *)
    | Variant_get_if : 'p Type.t * 'p t -> 'p t  (** [std::get_if<T>(e)] *)
    | Foreign : Foreign.use * 'p Foreign.t -> 'p t
        (** an inline mapping's term template instantiated at one use *)
    | Integer_conversion : Integer_conversion.t * 'p Type.t * 'p t -> 'p t
        (** a value converted to an integer or enumeration type:
            [static_cast<T>(e)], or [crane::saturating_cast<T>(e)] *)
    | Index : 'p t * 'p t -> 'p t  (** [e[i]] *)
    | Named_call : string * 'p Type.t list * 'p t list -> 'p t
        (** a function named by its C++ name, with explicit template
            arguments, applied: [f<Ts...>(args)] *)
    | Mapped_operation : GlobRef.t * 'p t -> 'p t
        (** an operation mapping's structured body lowered at one use
            ({!Cpp_passes.Structured_operation}): printed as the body, the
            global named so that the mapping's headers are included *)
end =
  Expr

and Binding : sig
  (** Whether an assignment to a variable also declares it. *)
  type _ t =
    | Declare : 'p Type.t * Core.Binder.t option -> 'p t
        (** [T x = e;], with the Core binder [x] stands for, if any *)
    | Declare_deduced : lowered Value_type.t * Core.Binder.t option -> lowered t
        (** [auto x = e;]: C++ deduces the variable's type, and lowering
            records what it synthesised for [e] so that a pass reading the
            variable's type reads it rather than reconstructing it from [e].
            Resolution writes it [Declare (Auto, b)]. *)
    | Existing : 'p t  (** [x = e;] *)
    | Declare_static : 'p Type.t -> 'p t  (** [static T x = e;] *)
end =
  Binding

and Match : sig
  (** The value a {!Stmt.Match} dispatches on. *)
  type 'p scrutinee = {
    expr : 'p Expr.t;
    access : Access.t;
    owned : bool;
        (** the scrutinee is owned (a last use or an explicit move), so its
            payload's fields may be moved out *)
    flat : bool;
        (** a flat single-constructor inductive with no variant wrapper:
            bound directly, with neither [std::get] nor
            [std::holds_alternative] *)
  }

  (** One structured binding of a branch. *)
  type 'p field_binding = {
    name : Id.t;
    type_ : 'p Type.t;
    used : bool;
        (** whether the branch body reads the binding; one it does not is
            written as the placeholder [_] where the target standard has
            one *)
    binder : Core.Binder.t option;
  }

  (** A branch of a {!Stmt.Match}. *)
  type 'p branch = {
    ctor_type : 'p Type.t;
    var : Id.t option;
    field_bindings : 'p field_binding list;
    extra_conditions : 'p Expr.t list;
    body : 'p Stmt.t list;
  }
end =
  Match

and Custom_match : sig
  (** How a custom match holds its scrutinee. *)
  type scrutinee_hold =
    | Owned
    | Borrowed

  (** One piece of an instantiated match template, a hole standing for what
      its placeholder names. *)
  type piece =
    | Text of string
    | Scrutinee of {parenthesised : bool}  (** [%scrut] *)
    | Matched_type  (** [%ty], the scrutinee's type *)
    | Type_argument of int  (** [%t{i}] *)
    | Branch of int  (** [%br{i}], branch [i]'s body *)
    | Binder of int * int  (** [%b{i}a{j}], branch [i]'s binder [j] *)
    | Binder_type of int * int  (** [%b{i}t{j}], that binder's type *)

  (** A match template, instantiated or not. *)
  type _ instantiation =
    | Uninstantiated : lowered instantiation
    | Instantiated : piece list -> 'p instantiation

  (** A variable a branch binds. *)
  type 'p param = {
    name : Id.t;
    type_ : 'p Type.t;
    used : bool;
        (** whether the branch body reads it; one it does not, in a
            structured binding, is written as the placeholder [_] where the
            target standard has one *)
    binder : Core.Binder.t option;
  }

  (** A branch: the variables it binds, the constructor's type, its body. *)
  type 'p branch = {
    params : 'p param list;
    type_ : 'p Type.t;
    body : 'p Stmt.t list;
  }

  (** A custom match statement. *)
  type 'p t = {
    return_type : 'p Type.t;
    scrutinee : 'p Expr.t;
    type_args : 'p Type.t list;
    branches : 'p branch list;
    template : string;  (** the user's match template, as written *)
    inductive : GlobRef.t;  (** the inductive the template is mapped for *)
    hold : scrutinee_hold;
    pieces : 'p instantiation;
        (** the template instantiated, once resolution has done it *)
  }
end =
  Custom_match

and Foreign_block : sig
  (** A multi-statement inline mapping bound to a variable, before its
      template is instantiated. *)
  type 'p t = {
    custom : GlobRef.t;  (** the mapped global *)
    template : string;
    result : Id.t;  (** the variable the block assigns ([%result]) *)
    result_type : 'p Type.t;
    values : 'p Expr.t list;
    type_args : 'p Type.t list;
    binder : Core.Binder.t option;  (** the Core binder [result] stands for *)
  }
end =
  Foreign_block

and Stmt : sig
  (** A C++ statement. *)
  type _ t =
    | Return : 'p Expr.t option -> 'p t
    | Declare : Id.t * 'p Type.t * Core.Binder.t option -> 'p t
        (** [T x;], uninitialised, with the Core binder [x] stands for *)
    | Bind_variable : Id.t * 'p Binding.t * 'p Expr.t -> 'p t
    | Expression : 'p Expr.t -> 'p t
    | Custom_match : 'p Custom_match.t -> 'p t
    | Throw : string -> 'p t  (** [throw std::logic_error(msg);] *)
    | Throw_value : 'p Expr.t -> 'p t  (** [throw e;], a mapping's own exception *)
    | Switch : {
        scrutinee : 'p Expr.t;
        enum : GlobRef.t;
        branches : (Id.t * 'p t list) list;
        default : 'p t list option;
      }
        -> 'p t  (** a switch over an enum class *)
    | Assert : Precondition.t -> 'p t
    | If : {
        condition : 'p Expr.t;
        then_ : 'p t list;
        else_ : 'p t list;
      }
        -> 'p t
    | If_constexpr : {
        test : 'p Type_test.t;
        then_ : 'p t list;
        else_ : 'p t list;
      }
        -> 'p t
    | If_declaration : {
        name : Id.t;
        type_ : 'p Type.t;
        init : 'p Expr.t;
        then_ : 'p t list;
        else_ : 'p t list;
      }
        -> 'p t  (** [if (T x = init) ... else ...] *)
    | While_declaration : {
        name : Id.t;
        type_ : 'p Type.t;
        init : 'p Expr.t;
        body : 'p t list;
      }
        -> 'p t  (** [while (T x = init) ...]: [init] evaluated before each turn *)
    | Foreign_text : string -> 'p t
    | Comment : string -> 'p t
        (** [// text] on a line of its own: what the statements after it do
            that their C++ does not say, decided where that is known *)
    | Local_struct : Id.t * (Id.t * 'p Type.t) list -> 'p t
        (** a struct of data members declared in a body *)
    | Local_type_alias : Id.t * 'p Type.t -> 'p t
    | Structured_binding : 'p Unpacking.t * Id.t list * 'p Expr.t -> 'p t
        (** [const auto& [xs...] = e;] or [auto [xs...] = e;] *)
    | Declare_value_initialized : Id.t * 'p Type.t -> 'p t  (** [T x{};] *)
    | Assign : 'p Expr.t * 'p Expr.t -> 'p t
    | For_range : Id.t * 'p Expr.t * 'p t list -> 'p t
        (** [for (auto& x : e) ...] *)
    | While : 'p Expr.t * 'p t list -> 'p t
    | Block : 'p t list -> 'p t
    | Continue : 'p t
    | Break : 'p t
    | Match : 'p Match.scrutinee * 'p Match.branch list * 'p t list option -> 'p t
        (** a dispatch on an inductive value's constructor: its branches and
            an optional default *)
    | Foreign_block : lowered Foreign_block.t -> lowered t
        (** instantiated by resolution into the declaration of its result,
            initialised by the mapping's statements *)
end =
  Stmt

and Foreign : sig
  (** What an inline mapping's text does with its arguments. *)
  type shape =
    | Identity  (** [%a0]: its first argument, unchanged *)
    | Pair_projection of string
        (** reads the named member ([first] or [second]) of its one
            argument *)
    | Other

  (** How an inline mapping's text is printed. *)
  type form =
    | Block  (** a statement block, invoked in place where it is a value *)
    | Bare_callee  (** no placeholder: a callee applied to the arguments *)
    | Templated  (** placeholders the arguments are spliced into *)

  (** An inline mapping's replacement text, classified once
      ({!Base.Table.inline_template}). *)
  type template = {
    text : string;
    form : form;
    shape : shape;
    passes_through : int option;
        (** the argument the text is, alone: the text writes nothing
            around it *)
    splices : int list;
        (** how many times the text names each argument, up to the last it
            names *)
  }

  (** Custom extraction metadata of a mapped global. *)
  type 'p custom = {
    inline : template option;
    custom_yields : 'p Type.t option;
  }

  (** A piece of a container's element box ([BoxedComponent]). *)
  type wrapper_piece =
    | Wrapper_text of string
    | Wrapper_element

  (** One piece of an instantiated mapping. *)
  type piece =
    | Text of string
    | Type_argument of int  (** [%t{i}] *)
    | Element of int * wrapper_piece list option
        (** [%elem{i}]: type argument [i], inside the container's
            element box where it recurses *)
    | Value of int  (** [%a{i}] *)
    | Yields  (** [%ret], the type the use yields *)
    | Result  (** [%result], the variable a block assigns *)
    | Statement_end  (** the end of one of a block's statements *)

  (** How a term template is used. *)
  type use =
    | Constant  (** the text alone: a constant, or a callee a [Call] applies *)
    | Call  (** applied to its arguments *)
    | Block_value of Written_capture.t
        (** a block used as a value: a lambda with this capture, invoked in
            place *)
    | Statements  (** a block assigning a declared variable *)

  (** A mapping's text instantiated at one use. *)
  type 'p t = {
    custom : GlobRef.t;
    types : 'p Type.t list;
    values : 'p Expr.t list;
    yields : 'p Type.t option;
    pieces : piece list;
  }
end =
  Foreign

and Value_category : sig
  (** The value category of an expression, an lvalue split by [const]. *)
  type t =
    | Mutable_lvalue
    | Const_lvalue
    | Xvalue
    | Prvalue
end =
  Value_category

and Invocation : sig
  (** One way a body invokes a callable parameter: the category of the
      callable and of each argument, at the type the signature gives it. *)
  type 'p t = {
    callable : Value_category.t;
    args : (Value_category.t * 'p Type.t) list;
  }
end =
  Invocation

and Parameter_kind : sig
  (** What kind of template parameter a parameter is. *)
  type _ t =
    | Typename : 'p t
    | Typename_default : 'p Type.t -> 'p t
    | Template : int -> 'p t  (** a template template parameter of this arity *)
    | Callable_declared : lowered Type.t list * lowered Type.t -> lowered t
        (** a callable parameter as its declaration types it, before the
            body that settles its constraint is final *)
    | Invocable : 'p Invocation.t list * 'p Type.t -> 'p t
        (** a callable parameter as the final body invokes it *)
    | Concept : GlobRef.t * 'p Type.t list -> 'p t
end =
  Parameter_kind

and Template : sig
  (** A template parameter list. *)
  type 'p parameters = ('p Parameter_kind.t * Id.t) list
end =
  Template

and Constexpr : sig
  (** Whether a definition may be written [constexpr]. *)
  type _ t =
    | Undecided : lowered t
    | Eligible : 'p t
    | Ineligible : 'p t
end =
  Constexpr

and Visibility : sig
  (** The access specifier a struct member is written under. *)
  type t =
    | Public
    | Private
end =
  Visibility

and Section : sig
  (** A BDE section tag grouping struct members. *)
  type t =
    | Types
    | Data
    | Creators
    | Manipulators
    | Accessors
    | Untagged
end =
  Section

and Receiver : sig
  (** Which receivers a method may be called on. *)
  type ref_qualifier =
    | Any
    | Lvalue
    | Rvalue

  (** Whether, and how, a method takes [this]. *)
  type t =
    | Static
    | Instance of {
        this_position : int;
        is_const : bool;
        ref_qualifier : ref_qualifier;
        returns_field : bool;
            (** the method returns one field of its receiver as it is *)
      }
end =
  Receiver

and Method : sig
  (** A member function. *)
  type 'p t = {
    name : Id.t;
    globref : GlobRef.t option;
    type_params : 'p Template.parameters;
    return_type : 'p Type.t;
    params : (Id.t * 'p Type.t) list;
    body : 'p Stmt.t list;
    receiver : Receiver.t;
    is_inline : bool;
    no_pure : bool;
        (** never [constexpr]: a method with a monadic return type performs
            effects even where its erased C++ type looks pure *)
    constexpr : 'p Constexpr.t;
    is_noexcept : bool;
    is_conversion : bool;
        (** a conversion function, written [operator R()] with no return
            type of its own: to another instantiation of the struct's
            template, written only where the unit converts
            ({!Cpp_passes.Unit_program}) *)
    binders : (Id.t * Core.Binder.t) list;
        (** the Core binder each parameter stands for, by the parameter's
            name, where translation bound it for one *)
    modes : (Id.t * Param_mode.t) list;
        (** how each parameter is passed, by the parameter's name *)
    receiver_binder : Core.Binder.t option;
        (** the Core binder the receiver stands for, where there is one *)
    control : Control_ir.Outcome.t;
        (** what control lowering made of the method: the ControlIR loop
            the body already is, where it was lowered from there (no later
            pass lowers its control), or why it is left as generated *)
  }
end =
  Method

and Constructor : sig
  (** A constructor. *)
  type 'p t = {
    type_params : 'p Template.parameters;
    params : (Id.t * 'p Type.t) list;
    delegate : 'p Expr.t option;
        (** what it hands another constructor of the struct, which then
            initialises the members in place of [inits] *)
    inits : (Id.t * 'p Expr.t) list;
    body : 'p Stmt.t list;
    explicit : bool;
    noexcept : bool;
    from_instantiation : bool;
        (** converts from another instantiation of the struct's template;
            written only where the unit converts
            ({!Cpp_passes.Unit_program}) *)
  }
end =
  Constructor

and Deferred_struct : sig
  (** A data-only nested struct holding values of the struct it is nested
      in, written as a member template defaulting to its owner. *)
  type 'p t = {
    ctor : GlobRef.t;  (** the constructor whose alternative it is *)
    name : Id.t;
    selves : (Id.t * 'p Type.t) list;
    fields : (Id.t * 'p Type.t) list;
  }
end =
  Deferred_struct

and Out_of_line : sig
  (** A member that can be declared in its struct and defined after it. *)
  type 'p t =
    | Method of 'p Method.t
    | Destructor of 'p Stmt.t list
end =
  Out_of_line

and Field : sig
  (** A struct member. *)
  type 'p t =
    | Data of Id.t * 'p Type.t
    | Entity_data of GlobRef.t * 'p Type.t
        (** a data member named by the global of its record field *)
    | Method of 'p Method.t
    | Constructor of 'p Constructor.t
    | Destructor of 'p Stmt.t list
    | Nested_struct of GlobRef.t * Id.t * 'p member list
        (** a constructor's alternative: the constructor, the struct's
            name and its members *)
    | Deferred_struct of 'p Deferred_struct.t
    | Nested_type_alias of 'p Template.parameters * Id.t * 'p Type.t
    | Out_of_line_declaration of 'p Out_of_line.t
    | Deleted_default_constructor
    | Defaulted_special_members

  (** A member with its visibility and section. *)
  and 'p member = 'p t * Visibility.t * Section.t
end =
  Field

and Namespace : sig
  (** The struct an inductive at namespace scope is wrapped in, and whether
      it is written as one struct with the struct it holds. *)
  type wrapper = {
    ref_ : GlobRef.t;
    merges : bool;
  }
end =
  Namespace

and Struct : sig
  (** A struct: its members, and what the [struct] line says. *)
  type 'p t = {
    ref_ : GlobRef.t;
    fields : 'p Field.member list;
    type_params : 'p Template.parameters;
    constraint_ : 'p Expr.t option;
    needs_shared_from_this : bool;
        (** inherit [enable_shared_from_this], as a method returns [this] *)
  }
end =
  Struct

and Member_definition : sig
  (** A member defined outside the struct that declares it; [type_params]
      are the struct's. *)
  type 'p t = {
    owner : GlobRef.t;
    enclosing : Namespace.wrapper option;
    type_params : 'p Template.parameters;
    member : 'p Out_of_line.t;
  }
end =
  Member_definition

and Type_alias : sig
  (** A type alias, possibly naming a type without defining it. *)
  type 'p t = {
    type_params : 'p Template.parameters;
    name : GlobRef.t;
    rhs : 'p Type.t option;
    note : string option;
  }
end =
  Type_alias

and Variable : sig
  (** A global variable and its initialiser. *)
  type 'p t = {
    ref_ : GlobRef.t;
    type_ : 'p Type.t;
    init : 'p Expr.t;
    constexpr : 'p Constexpr.t;
  }
end =
  Variable

and Function : sig
  (** The qualified name a function is written under: never empty. *)
  type 'p path = {
    outer : GlobRef.t * 'p Type.t list;
    inner : (GlobRef.t * 'p Type.t list) list;
  }

  (** A definition names every parameter and has a body; a declaration may
      leave a parameter anonymous.  Both hold their parameters in source
      order, as a call's arguments and a lambda's parameters are. *)
  type 'p shape =
    | Definition of (Id.t * 'p Type.t) list * 'p Stmt.t list
    | Declaration of (Id.t option * 'p Type.t) list

  (** A function declaration or definition. *)
  type 'p t = {
    path : 'p path;
    return_type : 'p Type.t;
    no_pure : bool;
        (** never [constexpr]: monadic functions and axiom stubs are not *)
    constexpr : 'p Constexpr.t;
    shape : 'p shape;
    binders : (Id.t * Core.Binder.t) list;
        (** the Core binder each parameter stands for, by the parameter's
            name, where translation bound it for one *)
    modes : (Id.t * Param_mode.t) list;
        (** how each parameter of a definition is passed, by the
            parameter's name *)
    control : Control_ir.Outcome.t;
        (** what control lowering made of the function: the ControlIR loop
            the body already is, where it was lowered from there (no later
            pass lowers its control), or why it is left as generated *)
    after_declaration : bool;
        (** a definition written after a declaration of it: the declaration
            is what a reader meets, and carries its comment *)
  }
end =
  Function

and Enum : sig
  (** An enum class. *)
  type 'p t = {
    ref_ : GlobRef.t;
    ctors : (Id.t * GlobRef.t) list;  (** each enumerator and its constructor *)
    type_params : 'p Template.parameters;
  }
end =
  Enum

and Decl : sig
  (** A declaration. *)
  type 'p t =
    | Template of 'p Template.parameters * 'p Expr.t option * 'p t
    | Namespace of Namespace.wrapper option * 'p t list
    | Function of 'p Function.t
    | Struct of 'p Struct.t
    | Variable of 'p Variable.t
    | Extern_variable of GlobRef.t * 'p Type.t
        (** a variable the implementation file defines, declared [extern] in
            the header *)
    | Concept of GlobRef.t * 'p Expr.t
    | Static_assert of 'p Expr.t * string option
    | Type_alias of 'p Type_alias.t
    | Struct_forward_declaration of 'p Template.parameters * GlobRef.t
    | Merged_struct_members of 'p Struct.t
        (** the members a promoted inductive contributes to the struct it
            was merged into *)
    | Member_definition of 'p Member_definition.t
    | Enum of 'p Enum.t
end =
  Decl

and Inductive_kind : sig
  (** How an inductive is written in C++. *)
  type t =
    | Sum  (** a [std::variant] of its constructors *)
    | Enum  (** an enum class *)
    | Record of GlobRef.t option list
    | Eponymous_record of GlobRef.t option list
        (** a record merged into its module's struct *)
    | Type_class of GlobRef.t option list  (** a concept *)
end =
  Inductive_kind
