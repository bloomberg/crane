# Parked STM files

These files, from Justine Frank's `justine/stm` branch, do not build or are
not used yet. `theories/Monads/STM/dune` excludes this directory
(`dirs :standard \ wip`), so dune neither copies nor compiles them. Their
imports still name the paths they had before the move
(`Crane.Monads.STMDefsAxiom`, `Crane.Monads.STM.TL2`).

The one STM interface is `Monads.STM`, shaped as `Monads.Global`: TVars over
a location type `T` (`STM.TVarClass`), typed by `V : T -> Type` at explicit
indices, with transactions (`atomically`, `retry`, `or_else`). It supersedes
the axiomatised track below, pending Justine's decision. The models over it
(`WriteLog`, `SGL`, `AtomicTransactions`, `TL2`) and their tests
(`STMTests`) live in `..`.

| File | Why it is parked |
|------|------------------|
| `STMModels.v` | Needs `rocq-coinduction` (`Coinduction`) and `rocq-relation-algebra` (`RelationAlgebra`), optional dependencies that are not declared; unfinished. Imports `TL2`, written for the old keyed interface. |
| `STMDefsAxiom.v` | The axiomatised `TVar` interface (`../TODO.md`). Ported to typed mappings and compiles, but defines a second `TVar`/`tvarE`/`atomically` beside `Monads.STM`. Its commented-out specification needs `Coinduction`. |
| `WriteLogAxiom.v` | Unfinished (`../TODO.md`: store the TVar's number): fails at `log_write`, "Cannot infer this placeholder of type tvar_log". |
| `TL2Axiom.v` | Unfinished: refers to a `V` it no longer binds ("The reference V was not found"). |
| `AtomicTransactionsAxiom.v` | Unfinished: refers to a `V` it no longer binds ("The reference V was not found"). |
