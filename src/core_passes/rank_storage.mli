(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Where a value of quantified type ({!Core.Type.Forall}) is stored, made
    explicit.  C++ holds a polymorphic value -- a generic lambda, a callable
    deduced as one -- as a parameter, a local or a capture, but not where a
    type is written for it: a field, a foreign callable's parameter, a type
    argument.  Extraction leaves those quantifiers erased, so a quantified
    value flowing into one meets a type that is not a quantifier, at a
    coercion ({!Core.Expr.Coerce}).  This pass, the first of the core passes,
    makes each such boundary the boxing it is: the coercion's source becomes
    {!Core.Type.Boxed_quantifier} and its value the quantified one
    instantiated at the box,

    {[ Coerce (v : Forall q => t)  ~>  Coerce ((fun _ => v Unknown) : Boxed q => t) ]}

    so lowering meets a monomorphic callable there and nothing else. *)

(** The program with every stored quantified value boxed.  That no
    quantifier is left where C++ cannot make it polymorphic -- as a
    coercion's source into a type that is no quantifier, inside a type
    argument, or in an instantiation -- is checked with the rest of the
    Core invariants, after every core pass ({!Check}). *)
val structure : Core.Program.extracted -> Core.Program.extracted
