# Parked STM files

These files, from Justine Frank's `justine/stm` branch, do not build yet.
`theories/Monads/STM/dune` excludes this directory (`dirs :standard \ wip`),
so dune neither copies nor compiles them. Their imports still name the paths
they had before the move (`Crane.Monads.STMDefsAxiom`, `Crane.Monads.STM.TL2`):
move a file back when it builds. See `../TODO.md` for the planned direction.

| File | Why it is parked |
|------|------------------|
| `STMModels.v` | Needs `rocq-coinduction` (`Coinduction`) and `rocq-relation-algebra` (`RelationAlgebra`), which are not dependencies; unfinished. Imports `TL2`. |
| `STMDefsAxiom.v` | The axiomatised `TVar` interface that `TODO.md` plans to switch to. Ported to typed mappings and compiles, but defines a second `TVar`/`tvarE`/`atomically` beside `Monads.STMDefs`; parked until the two are reconciled. Its commented-out specification needs `Coinduction`. |
| `WriteLogAxiom.v` | Unfinished (`TODO.md`: store the TVar's number): fails at `log_write`, "Cannot infer this placeholder of type tvar_log". |
| `TL2Axiom.v` | Unfinished: refers to a `V` it no longer binds ("The reference V was not found"). |
| `AtomicTransactionsAxiom.v` | Unfinished: refers to a `V` it no longer binds ("The reference V was not found"). |
| `TL2.v` | Unfinished: `handle_tvar_log_tl2` has unresolved implicit arguments (the file says this function and the rest are broken). |
| `STMTests.v` | Imports `TL2` and computes with `run_tl2_fork`. |
