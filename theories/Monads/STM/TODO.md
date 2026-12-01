# STM notes and TODOs

## The unified pattern, the universe pattern, or axiomatised TVars

`Monads.STM` follows `Monads.ST`: programs are written against an abstract
`STM.TVars` (only the type `STM.tvar`), their value types chosen by
`ST.Code V A` instances, and run by `STM.run`, which takes them polymorphic in
the `TVars`. Only the model (`STM.model_tvars`) knows that a TVar is a
location of `ST`'s store (`ST.mem`), so the models compute with every TVar in
that one store while no program can forge or take apart a TVar.

This supersedes the universe pattern (explicit indices into a location type
`T`, with `make_tvar` and `tvar_index` in the class) and the axiomatised track
(`wip/*Axiom.v`, `wip/STMDefsAxiom.v`), which makes TVars opaque by axioms. The
latter is parked pending Justine's decision; see `wip/README.md`. Its notes:

`WriteLogAxiom.v` needs to be updated to store the corresponding natural
number for the TVar to get computational equality. Alternatively the use of
write logs can be dropped in favor of giving semantics for a global
transaction store with unique transaction IDs that can either be committed or
aborted. The start of this method can be found in `AtomicTransactionsAxiom.v`.
