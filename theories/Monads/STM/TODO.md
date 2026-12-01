# STM notes and TODOs

## Universe pattern or axiomatised TVars

`Monads.STM` keeps the universe pattern, as `Monads.Global` does: a TVar
made at index `idx` holds a `V idx` at a location of type `T`, so the models
compute with every TVar in one heterogeneous store (`Monads.Store`). A
program cannot inspect a TVar's location: `STM.make_tvar` and
`STM.tvar_index` belong to the models, and extraction skips them.

The axiomatised track (`wip/*Axiom.v`, `wip/STMDefsAxiom.v`) makes TVars
opaque by axioms instead. It is parked pending Justine's decision; see
`wip/README.md`. Its notes:

`WriteLogAxiom.v` needs to be updated to store the corresponding natural
number for the TVar to get computational equality. Alternatively the use of
write logs can be dropped in favor of giving semantics for a global
transaction store with unique transaction IDs that can either be committed or
aborted. The start of this method can be found in `AtomicTransactionsAxiom.v`.
