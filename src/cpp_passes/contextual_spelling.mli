(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What a context states needs no spelling of its own.

    {b Numerals} are spelled bare where the type they are converted to is
    stated.

    A numeral of a type whose mapping writes it with
    [ContextualIntegerToken] -- [nat]'s [UINT64_C(5)] -- and whose value is
    an [int] ({!Cpp_ir.Grammar.Numeral.t.bare}) is written as its bare
    digits, [5], wherever C++ converts it to its own type before anything
    can observe the type of the literal:
    {ul
    {- the initialiser of a variable declared at the numeral's type (not
       [auto]), local or global;}
    {- the value a [return] returns from a function or lambda whose
       declared return type is the numeral's type (not deduced);}
    {- the value assigned to a variable declared at the numeral's type;}
    {- an index, [a[5]], converted to the subscript's own parameter type;}
    {- an element of a list built by its list factory, where the type the
       factory takes it at is known ({!List_literals});}
    {- an argument of a call of a function the unit plans, whose parameter
       is declared at the numeral's type, by value or by reference: a
       template parameter the call states the argument of (not deduced)
       read as that argument;}
    {- an argument of a method the unit plans, whose parameter is declared
       at the numeral's type;}
    {- an argument of a constructor's factory, [List<uint64_t>::cons(5,
       ..)], or a value of a record's aggregate initialisation, [state<K,
       A>{.., 0}], whose field is of the numeral's type, or of a variable
       of the inductive the class's type arguments give that type;}
    {- an argument of a saturating operator whose type is stated,
       [crane::saturating_sub<uint64_t>(n, 1)];}
    {- a value an operation mapping stores as a component
       ({!Base.Mapping_operation.stored}): [arr[i] = 0], the element a new
       array is filled with;}
    {- an operand of an arithmetic, bitwise or comparison operator, or an
       arm of a conditional, whose other operand is not a literal and has
       the numeral's type (a local declared at it, an operation of the
       numeral's type mapped as a structured body, a record field read at
       it, an operator on such):
       the usual arithmetic conversions then give the other operand's type,
       which is at least as wide as [int]; the count of a shift, whose type
       never decides the result's.}}
    Everywhere else the numeral keeps its typed spelling: an argument of
    any other call (nothing there says whether the parameter's type is
    deduced),
    a braced initialiser, a [std::make_pair] or [std::make_optional]
    argument, an [auto] variable, a deduced return, a conditional whose other
    arm is a literal too or has another type.  A numeral whose value is not
    an [int] -- [INT64_MIN], one above [INT32_MAX] -- has no bare spelling.

    {b An aggregate a factory constructs in place},
    [std::make_shared<T>(T{a, b})], is the factory's arguments,
    [std::make_shared<T>(a, b)] (C++20 aggregate initialisation from a
    parenthesised list), where its type argument is the aggregate's, at
    most one value may have an effect -- a factory's arguments are
    evaluated in no set order -- and none is a braced list.

    {b A counted pointer's raw pointer}, [crane_raw(p)], is [p.get()] where
    [p] is a local declared a counted pointer: the overload [crane_raw]
    chooses is the one its declared type states.

    {b A saturating operator's type}, [crane::saturating_sub<uint64_t>(a, b)], which
    a structured mapping writes where its operands' one type is known
    ({!Structured_operation}), goes where both operands evidently have it --
    a local declared at it, a numeral of it, an operator on such -- and
    deduction gives it: [crane::saturating_sub(hi, lo)].

    A pass of {!Pipeline}, after the mappings are instantiated
    ({!Erasure.instantiate_foreign}), so that it sees the operators a
    structured mapping lowers to, and before anything reads a numeral's
    spelling. *)

(** [transform_decl u d]: [d], a declaration of the unit [u], with what its
    contexts state not spelled again. *)
val transform_decl : Unit_plan.Context.t -> Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
