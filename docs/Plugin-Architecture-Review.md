# Crane plugin architecture review

Reviewed `src/` at `f053aff6c`. The scope is the Rocq plugin from vernacular commands through C++
rendering, with emphasis on pass boundaries, ownership of compiler decisions, and invariants the OCaml types
can enforce. The [compiler pipeline guide](Compiler-Pipeline.md) describes the current stages.
The [implementation plan](#implementation-plan) breaks the refactors into pull requests with
dependencies and acceptance checks.

## Recommendation

Start with **the boundary between call planning and expression lowering**. Give one representation
responsibility for the callee, argument roles, concrete C++ grouping, and destination of each argument.
Lower each argument against that representation. Crane already has much of this in `Elaborated_call`,
`Callable_abi`, and `Calls.lower_call`. The refactor pays off when a second traversal or a special case in
lowering can stop recovering the same information.

Next, make **a planned unit** and **a prepared file pair** explicit values. Unit planning already computes
most of what generation and rendering need. Handing those values across the boundaries would remove more
implicit ordering than further subdividing the existing lists of passes. Close the Core phase constructors
in parallel if the team wants a small, independent first patch.

| Priority | Refactor | Success criterion | Relative scope |
| --- | --- | --- | --- |
| 1 | Give an application one lowering plan | The migrated call family has one producer of argument destinations and grouping, with explicit preconditions for consuming the plan | Medium for one family, large for the full surface |
| 2 | Require a complete unit plan and pass finished input to rendering | Generation requires a complete plan, and each renderer receives its scheduled input and header demands as values | Medium to large |
| 3 | Give mapped operands an explicit preparation step | Both statement and initializer positions share operand scheduling, and template expansion consumes prepared operands | Medium |
| 4 | Close the Core phase transitions | A caller cannot certify an arbitrary transformation as normalization, and proof display has an explicit path | Small to medium |
| 5 | Carry loop choices and move facts as artifacts | Keep, decline, and machine construction have explicit meanings, and a committed machine comes with the information its builder needs | Large |
| 6 | Isolate frontend reconstruction state and binder layout | Extraction owns its mutable solver, and a frozen schema and its global type index cross into the backend together | Large, best approached in slices |

The scope estimates are relative judgments from the implementation. The order assumes behavior-preserving
migration is the default, including stable public C++ names and signatures, separate extraction, evaluation
and ownership semantics, and comparable generated source. A deliberately changed output should have a
reviewable reason and focused regression coverage.

## Where the current design is strong

- **Core freeze is a genuine language boundary.** The grammar index makes a mutable reconstruction cell
  constructible only at the extracted phase. Freezing turns solved cells into their solutions and unsolved
  cells into immutable open annotations. The freezer can preserve sharing where it matters. Use this as the
  model when a constructor really must disappear. [Core phases](../src/core/phase.ml) ·
  [Freezer](../src/core/freezer.ml) · [Core phase implementation](../src/core_passes/phase.ml)
- **Resolved CppIR and CppAST already give the writer a smaller language.** CppIR has phase-specific
  constructors and an explicit conversion to the resolved phase. CppAST has resolved leaves and a structured
  layout. The type boundary and the dependency rule that prevents the printer from reaching lowering are
  both worth preserving. [CppIR grammar](../src/cpp_ir/grammar.ml) · [Resolution](../src/cpp_ir/resolve.ml)
  · [CppAST interface](../src/cpp_ast/cpp_ast.mli) · [Dependency checks](../scripts/check-module-deps.sh)
- **Crane already distinguishes several easy-to-confuse identities.** Scheme and template positions,
  reference identity, source entities, and generated entities have dedicated types. `Core.Nonempty` and the
  private constructors for global uses and recursive groups demonstrate how far simple OCaml types and smart
  constructors can go. [Scheme](../src/core/scheme.mli) · [Reference identity](../src/core/ref.mli) ·
  [Entity identity](../src/base/entity_id.mli) ·
  [Generated entity identity](../src/base/generated_entity_id.mli) · [Nonempty](../src/core/nonempty.mli)
- **The repository can observe and compare boundaries.** The manifest snapshots pass order, `CRANE_CHECK_IR`
  checks boundary invariants, and the generated C++ test drivers exercise observable behavior. Render-order
  and repeat-render probes give a practical baseline for removing state from emission.
  [Pass manifest](../unit_tests/pipeline_manifest.expected) ·
  [Pipeline probes](Compiler-Pipeline.md#10-checking-tracing-and-layering) ·
  [CI](../.github/workflows/build-ci.yml)

The nanopass principle I would apply is to give each transformation a small purpose and a precise input and
output contract. A sequence of same-language simplifications can still live in one pass list. Introduce a
different grammar where it removes forms that later consumers would otherwise handle or check. Use an
abstract artifact for a whole-program invariant that takes a walk or a fixed point to establish. This
distinction follows the framework's separation between defining a language and writing a pass over it.
[Sarkar, Waddell, and Dybvig](https://doi.org/10.1017/S0956796805005605) ·
[Nanopass Framework user guide](https://github.com/nanopass/nanopass-framework-scheme/blob/main/doc/user-guide.stex)
· [Keep and Dybvig](https://andykeep.com/pubs/np-preprint.pdf)

## 1. Give each application one lowering plan

### What happens today

`Core_plan.Elaborate` walks Core ahead of lowering and records argument roles, instantiations, and other
call facts. Its lookup identifies a use by callee, occurrence, and argument count. Several recorded sites
can agree or disagree. `elaboration` and `instantiation` can reconstruct the answer in the live environment
when the ahead-of-time walk has no usable entry. In checking mode they compare usable entries with live
answers, and distinguish at least some calls extended by translation from ordinary calls the walk missed.
That is a useful migration instrument. It also means that changing a call shape can require coordinated
changes to what the ahead-of-time walk predicts, what lowering builds, and what lookup considers a match.
[Elaboration](../src/core_plan/elaborate.ml#L967) ·
[Elaborated call interface](../src/core_plan/elaborated_call.mli)

After that, `Calls.lower_call` combines the instantiation, the destination, the callable ABI, and
template-argument decisions. `Position_plan` models coercion destinations ahead of expression lowering using
decisions such as `Calls.plan_call` and `Calls.argument_position`. `Application` takes its own path through
special applications, eta-expansion and result recovery. For example, `gen_application` separately looks up
a Core callee type and instantiates it to identify results that need recovering from a box. The main problem
is multiple sources of authority for the same C++ boundary, even where the code shares helpers.
[Call lowering](../src/core_to_cpp/calls.ml#L2591) ·
[Position planning contract](../src/core_to_cpp/position_plan.mli) ·
[Application result recovery](../src/core_to_cpp/application.ml#L2595) ·
[Region setup](../src/core_to_cpp/lowering_state.ml#L822)

There is a smaller representational issue at the same seam. The private `Elaborated_call.t` is built
through `of_roles`, which accepts an expression list and a parallel role list and pairs them using
`List.combine`. A mismatched length can reach the constructor, and the resulting record stores several projections of the same
pairings. The classified operand is the natural unit to pass across this interface. The testable rule is one
classification per supplied operand, preserved in source order. Source order, declared parameter positions,
and physical C++ grouping each serve a different purpose.
[Constructor](../src/core_plan/elaborated_call.ml#L30) ·
[Parameter positions](../src/core_plan/param_pos.mli)

### Refactor

1. Make the classifier build an ordered sequence of classified operands, with distinct cases for a regular
   operand, a supplied dictionary, an erased dictionary, surplus application, and a dropped operand. Where
   an operand comes with a proved or selected parameter position, give the case that position in its
   existing `Param_pos` numbering. Derive the primary, regular, excess, and ABI-ordered dictionary views
   from this sequence. Cache projections internally only if measurements justify it. Move `of_roles` callers
   to the paired representation before removing the parallel-list entry point.
2. After Core instantiation, make C++ call planning produce one private record per actual application. It
   should contain the callable form, written template arguments, the grouped runtime parameters and their
   destinations, evaluation obligations, and the result representation. Reuse `Calls.lower_call` and the
   existing ABI machinery to construct it. Keep the Core instantiation independent of C++ types. Account
   explicitly for a partial application's missing parameters and an overapplication's applications of the
   result, since their destinations follow different arrows.
3. Start with unchanged, saturated global calls inside ordinary function bodies. Have argument lowering take
   the plan's slots directly, and take the produced value type from the same plan. Keep the existing
   plan-versus-live comparison during the migration. Remove redundant lookup or argument-position
   reconstruction on this path once the plan supplies the answer. Extend in turn to partial and surplus
   applications, local callables, and method or dictionary dispatch.
4. Give genuinely new applications created during eta expansion or lifting an explicit construction path
   that establishes their own occurrence, scope, and destination. Make a missing plan for a migrated source
   call an invariant violation at the boundary where its plan should exist. A call synthesized in a new
   scope needs fresh planning, so encode that case separately from an unexpectedly unplanned source call.
   For operands whose producer supplies more type information as lowering proceeds, return a typed value and
   fit it against the selected destination at that point.

An end-state API could look like this. The module names are illustrative.

```ocaml
val plan_application : planning_context -> application -> Planned_application.t
val lower_application : lowering_context -> Planned_application.t -> Cpp_ir.Typed.t
```

The high-value part of the type is the plan's data. A `planned` marker on an unchanged application would
leave the consuming traversal reconstructing the C++ decision. Equally, a plan should describe one
application in its lexical and destination context. Reusing an occurrence from a copy or an eta expansion
requires the existing identity and scope rules. Preserve `Core.Occurrence` uniqueness checks and the lookup
diagnostics while converting each family. [Occurrence contract](../src/core/occurrence.mli) ·
[Global use construction](../src/core/global_use.ml)

**First patch.** Change `Elaborated_call.of_roles` to consume classified operands and extend its existing
role tests to cover an interleaved dictionary and erased operand. In the next patch, carry a planned C++
argument destination through one supported application family and remove one corresponding live
rederivation. Track fallback counts in the existing elaboration report and require zero unexplained misses
for that family. The named regressions below provide pressure from currying, destination-sensitive typing
and higher-rank local functions. [Elaborated call tests](../unit_tests/elaborated_call_test.ml) ·
[Call planning tests](../unit_tests/call_planning_test.ml) ·
[Partial global application](../tests/regression/partial_global_function_result_flat/PartialGlobalFunctionResultFlat.v)
·
[Reduced call and let grouping](../tests/regression/reduced_call_let_argument_grouping/ReducedCallLetArgumentGrouping.v)
·
[Nested local fixpoint return](../tests/regression/local_fix_function_result_nested_twice_typed_fit/LocalFixFunctionResultNestedTwiceTypedFit.v)

## 2. Make planning, generation, and rendering consume complete artifacts

### What happens today

`Unit_plan.Context.t` makes many unit facts explicit, and `Accumulated_plan` already represents facts
carried forward across units. The same public context record is used before and after its callable, scope,
naming and loop facts have been established. For example, `names` is an option and its documented fallback
is the table. `plan_layout` extends the context in a particular order. The driver then installs additional
facts for a dynamic extent in `Lowering_state` and uses `Base.Common` 's planning and emission phase during
the walk. A function that asks for the generic context often depends on an earlier call that its signature
cannot require. [Unit context](../src/unit_plan/context.mli) ·
[Accumulated plan](../src/driver/accumulated_plan.mli) ·
[Layout planning](../src/driver/extract_env.ml#L982) ·
[Lowering state](../src/core_to_cpp/lowering_state.ml#L585)

`Emit.Files.generate_ahead` already generates declarations and finishes them once through
`Cpp_passes.Unit_program`. The driver then plans file layout and aliases, renders both bodies, and checks
that generation and rendering made only the expected kinds of decisions. `Unit_program` exposes installation
and lookup, and the driver compares table sizes at checkpoints. The size check catches added entries. A
replacement at an existing key can leave that count unchanged, so this particular check is weaker than
eliminating write access at the seam. The Core fingerprints and repeated rendering check different
properties and remain valuable. [Unit program](../src/cpp_passes/unit_program.mli) ·
[Checkpoint check](../src/driver/extract_env.ml#L1092) ·
[Unit orchestration](../src/driver/extract_env.ml#L1586)

### Refactor

**First, close the generation input.** Keep a planning workspace for incremental layout, name registration,
and collecting facts from the current unit. Publish a private, complete compilation-unit plan only after
local and foreign callable planning and scope/name resolution. `generate_ahead` should require that value.
Have the few readers genuinely used during planning take a narrower planning input. The existing detached
context can remain a debugging or test entry point with an explicit constructor suited to that job. Replace
one backend fallback at a time with a required field on the complete plan. Name lookup is a good pilot
because the existing interface already documents where the fallback is needed. Preserve any genuine
external-name fallback as an explicit result of name resolution.

**Then close the rendering input.** Have generation return the finished `Unit_program.t` and its demands by
value. Pass that through layout, into a prepared file pair containing scheduled CppAST, constructor aliases
and required includes, selected target spellings, and per-file documentation and scope inputs. Let the file
renderers consume those prepared inputs. Some required spellings may still be obtained through pure lookups
over an immutable vocabulary. Move late header discovery into the existing demands pass or explicit results
from CppAST construction, with merge rules and probe data during the migration. Keep formatting and file IO
at the edge. [File generation](../src/emit/files.ml) · [Unit program](../src/cpp_passes/unit_program.mli) ·
[Header demand analysis](../src/cpp_passes/demands.mli) · [Printer](../src/emit/print.ml)

**Distinguish state by lifetime.** Keep Rocq `Summary` and `Lib` registration for command options,
directives and exported data that must follow sections, imports, and undo. Snapshot the inputs a compiler
invocation is meant to see, including typed mappings discovered in the current environment. Give visit sets,
name supplies, and temporary caches to a command or unit workspace. Keep the accumulated cross-unit layout
and previously decided ABI modes as explicit carry-forward data. Treat tracing and output bookkeeping as
outputs where feasible. `Base.State` already gives cells a declared lifetime, which makes it a good
migration inventory. Preserve undo and import behavior in tests when moving any table, including tables
whose current lifetime is subtle. [State interface](../src/base/state.mli) ·
[Registrations and caches](../src/base/table.ml) · [Mapping discovery](../src/base/mapping_discovery.ml) ·
[Driver initialization and reset](../src/driver/extract_env.ml#L1864)

Keep facts and policy as separate values where the distinction already exists. For example, the target
configuration stores `concurrent`, and the effective non-atomic RC and single-threaded decisions read
ambient requests again. A closed unit plan could store already selected effective policies, with a
constructor that applies the concurrency restriction once. Preserve the diagnostic behavior when a request
is withheld. This would let renders use stable, plan-owned spellings and keep the binding between a unit's
concurrency decision and its code generation local. [Target plan](../src/driver/target_plan.mli) ·
[Current concurrency choices](../src/base/table.ml#L3445)

**Acceptance.** Compile a unit whose header or implementation introduces lifted helpers, and a
separate-extraction program that calls a method or mapping in an earlier unit. Compare the files under both
render orders and repeat each render. Repeat compilation commands in one Rocq session with and without a
preceding failure. Compare the effective parameter modes and public header names, then verify that headers
compile standalone. Once a calculation travels in the complete unit plan, remove its equivalent installed
table or fallback from the migrated path.
[Separate extraction](../tests/regression/separate_extraction/SeparateExtraction.v) ·
[Cross-file methods](../tests/regression/sep_ext_cross_file_method/SepExtCrossFileMethod.v) ·
[Cross-file mapped strings](../tests/regression/sep_ext_cross_file_string/SepExtCrossFileString.v) ·
[State reset](../tests/regression/reset_state/ResetState.v)

## 3. Establish an operand preparation boundary before expanding mappings

### What happens today

`Cpp_passes.Pipeline.finish` already uses fine-grained passes and has a real `materialise` seam. It also
shows where a single pass type over lowered or settled declarations is too permissive. `temporaries` runs
before `shared_args` so an earlier single-use binding cannot disappear into text that mentions its operand
twice. `shared_args` runs before foreign expansion, which is the point at which a placeholder becomes actual
C++. The pass distinguishes unconditional evaluation sites, current operand effects, splice counts, in-place
uses, and the C++ storage needed for a computed value. Its statement and initializer paths have different
places to put bindings. [Pass order and comments](../src/cpp_passes/pipeline.ml#L200) ·
[Operand preparation](../src/cpp_passes/shared_args.ml)

The current HEAD regression is a concrete example. A GMP mapping emits a conditional, and its two branches
require the left operand in different expressions. A computed operand spliced into both branches can have a
GMP expression-template type. Materializing it as `mpz_class` gives the conditional compatible branch types.
Function bodies can put the binding before a statement, while a global initializer has to host it inside an
expression. This is one operand preparation problem with two placements.
[GMP initializer regression](../tests/regression/constant_mapped_operand_spliced_gmp/ConstantMappedOperandSplicedGmp.v)
· [Function-body regression](../tests/regression/nat_mod_operand_ternary_gmp/NatModOperandTernaryGmp.v)

### Refactor

- Take the current mapped-call representation and give operand preparation a single result. For each
  operand, that result should say where it is evaluated and how its value is referenced. The cases need to
  express direct use, a stable local, and evaluation whose result is discarded, with a distinction between
  owning storage and an lvalue alias. Preserve the effects and syntax distinctions already represented by
  typed mappings, including zero-use operands with effects and in-place arguments. For structured
  operations, bind the result to the folded splice plan already used by the compiler.
  [Mapping operation contracts](../src/base/mapping_operation.ml) ·
  [Structured operation folding](../src/cpp_passes/structured_operation.ml)
- Keep placement explicit. Have the surrounding lowering context place the ordered preparation either in a
  statement sequence or in an expression scope. A preparation for a conditional branch or short-circuit
  operand belongs inside the branch's evaluation context. Hoisting such a prelude unconditionally can change
  effects and lifetimes. Preserve canonical types when C++ `auto` would hold an expression-template proxy,
  and preserve mutable access when a mapped parameter requires an lvalue.
- Have foreign expansion consume the prepared representation, initially for one class of operation
  templates. The constructor should couple the template and its actual operands, so an ordinary lowered call
  with an unchecked argument list cannot enter that path. For legacy text, carry the existing validated
  tokens and conservative contract. Crane can check placeholder use and choose how to prepare operands. The
  meaning of arbitrary supplied C++ text still belongs to the trusted mapping contract.
  [Foreign template API](../src/cpp_ir/foreign_template.mli) ·
  [Mapping validation](../src/base/mapping_validate.mli)

This is a better first finishing-phase refinement than introducing a type per rewrite. `Erasure.settled` is
a private synonym over lowered declarations, and the public `finish` API already prevents external callers
from reordering its steps. Inside `finish`, some checks currently rerun a pass and compare the result. The
`Unlowered_conditional` and `Free_type_variable` checks even have to run before instantiation, where the
relevant form is still visible. When an invariant has a stable representation, validate that invariant
directly at the point where it is established. For a form that is reliably local to a node, consider an
indexed constructor if its absence simplifies multiple consumers. For scoped or semantic properties, keep
dedicated validators. `Cpp_ir.Resolve` should remain the final grammar conversion.
[Settled type](../src/cpp_passes/erasure.mli#L109) · [Obligation checks](../src/cpp_passes/pipeline.ml#L324)
· [Resolved grammar](../src/cpp_ir/resolved.ml)

**Acceptance.** Reuse the GMP initializer and function-body regressions. Add or identify a fixture combining
a mapped operation and an effectful operand in a branch, so the test can observe whether the operand runs at
the correct time and exactly once. Exercise a block-template binder and an in-place argument. Compare both
the compiled behavior and the generated source, especially inferred versus concrete local types and the
scope of new bindings.
[Block-template hygiene](../tests/regression/block_template_hygiene/BlockTemplateHygiene.v) ·
[Typed mapping access](../tests/regression/typed_mapping_access/TypedMappingAccess.v)

## 4. Reserve Core phase names for the transformations that earn them

`Core_passes.Phase` makes programs opaque, but its public `optimize` and `normalize` functions take
user-supplied transformations. The type records a transition through that function. `normalize Fun.id` is
well typed and an identity rewrite is trivially a fixed point. In the production driver, the `normalize`
pass list also runs `Spines.check`, and the phase checks occurrence uniqueness and normalization replay
under `CRANE_CHECK_IR`. Those guarantees come from the actual pass list and validators. Proof display
deliberately uses `optimize Fun.id` and then follows the normal freeze and normalization path. That use
identifies a second supported path into freezing. [Phase interface](../src/core_passes/phase.mli) ·
[Phase implementation](../src/core_passes/phase.ml#L237) ·
[Driver schedules](../src/driver/extract_env.ml#L1265) · [Proof display](../src/driver/extract_env.ml#L2629)

Give the production schedule a single owner. Have it expose a concrete transition from extracted to
optimized Core with inputs for keep roots and options, then a concrete transition from frozen to normalized
Core with named analysis dependencies. Expose a separate proof-display transition that freezes its extracted
input with the appropriate checks, or a concrete schedule option that explicitly skips optimizations. The
existing directory dependency order matters here. Putting a dependency on `Core_plan.Normalize` inside
`Core_passes.Phase` would reverse that order. Ownership of the normalized artifact can sit in the layer that
can already invoke both the early phase and the normalization passes, with `Core_passes.Phase` retaining the
actual grammar transition for freezing. Migrate existing production consumers to that artifact before
removing the old callback API. The manifest should still be derived from the schedule used to run the
passes. [Normalization schedule](../src/driver/extract_env.ml#L1311) ·
[Normalization implementation](../src/core_plan/normalize.ml) ·
[Dependency rules](../scripts/check-module-deps.sh)

Splitting `eta_expand`, `let_lambdas`, application spine normalization and recursive call binding into
opaque types is worthwhile only where a downstream operation consumes that specific invariant. Canonical
spines are a good candidate for a narrow constructor API. `Core_passes.Spines.apply` already builds them and
`Spines.check` verifies the form. Start by making synthesized applications go through the constructor
consistently. Keep a structural check for unique occurrences and for the recursive calls that must be
let-bound. These properties depend on a traversal and program context. For fixed-point diagnostics, compare
stable element identities and list shape before pairing fingerprints. The current `List.combine` in
`Phase.not_normal` assumes the element count stayed the same, so a shape-changing replay can fail before
reporting which invariant broke. [Spine contract](../src/core_passes/spines.mli) ·
[Normalization replay](../src/core_passes/phase.ml#L250)

**Acceptance.** Production callers have a single way to obtain a normalized program. Proof display goes
through its explicit path. Existing phase, normalization and fingerprint tests still pass. Add a validator
test for an invalid spine or a shape-changing replay if the implementation changes that diagnostic.
[Core phase tests](../unit_tests/core_phase_test.ml) ·
[Normalization tests](../unit_tests/normalize_test.ml) ·
[Fingerprint tests](../unit_tests/core_fingerprint_test.ml)

## 5. Give a committed loop the information needed to build it

Crane's `Control_ir.Term` already makes control explicit. It has separate nodes for tail jumps, construction
around a future result, resumption, and machine entries. Preserve that structure. The remaining negotiation
is spread across recursion strategy, `Lower_control` 's lookup, C++ parameter and storage analysis, and a
`Verdicts` registry. `lower_method`, for example, computes receiver provenance and can decline because a
receiver rebuilt in a turn cannot safely be held by the chosen machine. It can also report `Unlowered` when
a plan committed to a loop but positions cannot be found or the C++ transform leaves it alone. Those
outcomes have different meanings. The current probes already know the difference and should survive the
refactor. [ControlIR](../src/control_ir/term.mli) · [Recursion strategies](../src/core_plan/recursion.mli) ·
[Method lowering](../src/control_to_cpp/lower.ml#L726) · [Outcome](../src/control_ir/outcome.mli)

**First, make the outcome a value.** Move one path, such as method receiver selection, to return the
selected machine input or an explicit keep/decline result, with a structured reason. Decide where the
necessary Core, ABI and C++ representation facts are all available. That may be a pass just before C++
machine construction. Distinguish a supported decline from a compiler failure after commitment. Keep the
observed calls and verdicts alongside the generated declaration while migrating checks away from the
per-file registry. Report failures with loop identity, strategy, and the unmet prerequisite. Retain
user-configured behavior and current diagnostics for supported fallbacks.

**Next, make each committed machine's input coherent.** Use a record or variant per strategy that packages
the entry/target information, the mapping from Core parameters to written slots, and the information that
strategy needs. Frame machines need a resume and frame storage plan. Tail-modulo-cons needs a constructor
path and a valid hole. For example, a `Continue_into` representing a chain with at least one cell could use
`Core.Nonempty.t` after checking the producer and any empty-chain callers. Use `Continue` for a plain jump
wherever the two are currently semantically identical. Validate target membership, argument counts,
constructor hole positions, and consistent machine entry at construction. Prefer checked smart constructors
over type-level arities for these cross-node facts. `Control_ir.Term` is currently publicly constructible,
and its `cells` and jump arguments are lists, so those checks do useful work even without a larger grammar
redesign. [ControlIR constructors](../src/control_ir/term.mli) ·
[Control construction](../src/core_to_control/lower_control.ml) ·
[Frame storage](../src/control_to_cpp/frame_storage.mli)

**Keep ownership verification independent.** Preserve `Core_plan.Ownership` for interprocedural convention
decisions, region analysis for individual reads, moves and resume lifetimes, and the final move/borrow
checks over CppIR. When a machine builder consumes a storage or move decision, carry its plan in a value
keyed by the existing binder and occurrence identities. Let the CppIR checker validate the emitted tree
after rewrites. An OCaml variant can ensure a frame slot has an explicit storage choice. Its type alone
cannot establish liveness across a branch, alias freedom, or whether a user-supplied view escapes.
[Ownership planning](../src/core_plan/ownership.mli) · [Region analysis](../src/ownership_ir/region.mli) ·
[Final move checks](../src/ownership_ir/move_check.mli)

**Acceptance.** Start with the existing receiver-from-temporary decline and a successful method loop. Verify
there is one verdict for each planned loop and that the selected machine does not retain the recursive calls
it consumes. Extend the migration through frame captures, an adopted local fixpoint, and a reuse cursor read
across a jump. Test run behavior and stack use, because a silently retained recursive call can compile and
pass small-input tests.
[Receiver from a temporary](../tests/regression/loopify_receiver_from_temporary/LoopifyReceiverFromTemporary.v)
· [Frame capture](../tests/regression/loopify_frame_captured_gmp_local/LoopifyFrameCapturedGmpLocal.v) ·
[Adopted local fixpoint](../tests/regression/loopify_adopted_fix_alias_result/LoopifyAdoptedFixAliasResult.v)
· [Reuse cursor](../tests/regression/loopify_reuse_cursor_reads_field/LoopifyReuseCursorReadsField.v) ·
[Lowering unit tests](../unit_tests/lower_control_test.ml)

## 6. Isolate reconstruction state and derive binder views from one schema

### Move the solver toward the frontend

`Rocq_to_core.Extraction` interleaves kernel-term inspection, type reconstruction, binder erasure, and
recording facts downstream code needs. The large recursive function group includes type extraction,
inductives, constant schema recording, term extraction, applications, matches, and local fixpoints. There is
a concrete seam inside that group. `Base.Core_util` owns the metavariable supply, pending applications, and
skolem scope. Extraction additionally owns pending fills and binder-scope state. `Phase.zonk` uses one
freezer for both the program and types registered in `Base.Table`, which is important for annotations that
share a cell. It then freezes the global supply, and `new_meta` changes behavior to create an immutable open
annotation while frozen. This arithmetic of lifetimes is hard to infer from a frontend function signature.
[Extraction state and helpers](../src/rocq_to_core/extraction.ml#L28) ·
[Metavariable supply](../src/base/core_util.ml#L137) · [Type registry](../src/base/table.ml#L350) ·
[Zonking](../src/core_passes/phase.ml#L86)

Start with a reconstruction session for single-definition work. It should own the solver, lexical
reconstruction state, and deferred fills, with explicit inputs for the environment and facts the session
reads. It can use mutable cells internally. Extract closely related solver operations together, beginning
with meta creation and solving, and keep the pure Core operations available to later stages. Move the
program and its global type index across freeze together with one freezer. Give consumers that need
immutable open annotations an explicit supply for those annotations. Distinguish later work that genuinely
reconstructs types from a backend traversal producing an open annotation. Include proof display, queries
that extract a signature, mutual groups and later definitions in the same Rocq command in the migration
tests. The existing `find_extracted_type` widens a frozen type for frontend readers, so preserve the ability
to refer to previously frozen declarations without reviving their metas.
[Core widening](../src/core/widen.ml) ·
[Constant reconstruction entry](../src/rocq_to_core/extraction.ml#L3597) ·
[Proof display](../src/driver/extract_env.ml#L2629)

### Use the binder layout as evidence

`Core.Signature` and `Core.Schema` already record source argument erasure and the relationship between
scheme variables and source binders. There are still places where products, lambdas, signatures, and
expanded types are separately chopped or zipped. `extract_std_constant` is an example. It chooses how far to
eta-expand the body, trims `s` to the resulting lambda count, chops the expanded arrow list, then separately
builds the names and term environment. The differences among kernel binder positions, runtime positions and
scheme positions are essential. The relationships between them belong with the declaration schema.
[Constant extraction](../src/rocq_to_core/extraction.ml#L3597) · [Core schema](../src/core/schema.mli) ·
[Position types](../src/core/scheme.mli)

Begin with ordinary constant extraction. Build a checked binder layout at the point where both the kernel
products and extraction's erasure decisions are known. Store each source binder's declared role, any
associated Core type or scheme variable, and any runtime index it acquires. Derive the signature and runtime
binder view from that layout. Preserve Rocq kernel positions for configured implicits and dependent indices.
Make eta-expanded binders and any output placeholders explicit where they are produced, with the appropriate
provenance. Give constructors and local mutual fixes their own migration steps. They have different
dependency and type-reconstruction constraints. Avoid upfront tree-wide lowering of all proofs, types or
indices simply to create a separate erasure pass. The current frontend must inspect some of them to recover
constructor and callable types.

One later improvement is to preserve **why a type needs a runtime representation decision** at the handoff.
Core already distinguishes `Erased`, `Hole`, `Open`, and `Unknown`. Track where a concrete box is
requested, where type evidence remains unresolved, and where C++ deduction has an actual witness, especially
at the slot boundary. Keep explicit runtime boxing for legitimate dependent and higher-rank cases. The
existing typed-fit check and its allowlist give evidence about actual type-reconstruction debt. Use them to
select a family of failures and confirm the change removes entries or narrows a structural exception. A
global plan to eliminate `std::any` would combine legitimate semantics with unresolved reconstruction
defects. [Core type grammar](../src/core/grammar.ml) · [Typed fit](../src/core_to_cpp/typed_checks.ml) ·
[Allowlist](../unit_tests/typed_fit_allowlist.txt) ·
[Dependent vector regression](../tests/regression/dependent_vector_nth/DependentVectorNth.v)

## Matching the representation to the invariant

| Invariant | Recommended mechanism | Concrete Crane example |
| --- | --- | --- |
| A constructor disappears for all downstream readers | Index the grammar at the phase boundary | `Meta` at freeze, and unresolved CppIR at final resolution |
| A record is internally coherent or an input is required | Abstract type with a small, checked construction API | A classified call operand, a committed frame machine, or the complete plan needed by generation |
| A fact is scoped, relational or depends on control flow | Validate against the enclosing program and retain diagnostics | Occurrence uniqueness, call-plan correspondence, scope, move-after-read ordering, and lifetimes at machine resumption |
| A user supplies behavior foreign to the compiler | Validate the structural contract and compile and run representative examples | Typed mapping argument uses, placeholder binding, view conversions, and arbitrary C++ text |
| A transformation changes style or improves the same language | Use a named same-language pass and a shared traversal | Return simplification, branch layout, and dead stores |

Treat an optional field as a deliberate design choice. A question with a real negative answer, such as
whether an external symbol has a Crane-defined ABI, can return an option or a named result. A field that
starts empty because planning is still underway belongs on the planning workspace. A field supplied only for
one case belongs in that case's payload. An unfamiliar `None` often deserves one of these distinctions more
than it deserves a new phase parameter.

The existing `Core` and `Cpp_ir` grammars, recursive visitors, and pass manifests already provide much of
the infrastructure a nanopass refactor needs. Reuse `Cpp_ir.Map` and the existing Core binder-aware helpers
to keep each pass focused. For a new traversal, spell out whether it visits types in bodies, value arguments
in types, binders, nested declarations, and foreign template operands. Those edges matter for dependent
types and ownership. If traversal boilerplate becomes a repeated source of omissions, address that local
family after the first two migrations. Measure traversals and peak memory on the same extraction workloads
before making broad changes. [CppIR traversal](../src/cpp_ir/map.ml) ·
[Core traversal utilities](../src/base/core_util.ml) · [Benchmarks](../benchmarks)

## Implementation plan

I would open the first three pull requests in order. The first restores a usable test baseline. The next
makes the operand invariant local. The third tests the call-plan approach on one path through normal Rocq extraction. I would use the third PR to judge how much of the remaining call machinery can share the same
representation. The phase API cleanup can proceed independently once the baseline is usable.

| PR | Change | Depends on | What the PR should remove |
| --- | --- | --- | --- |
| 0 | Restore the baseline and select fixtures | — | The test build failure that masks other unit results |
| 1 | Classify each call operand once | 0 | `of_roles` and the parallel-list construction path |
| 2 | Reuse a C++ plan for saturated global calls | 1 | Live argument-position reconstruction and the separate coercion-position walk for the migrated calls |
| 3 | Extend the call plan to higher-order cases | 2 | Live reconstruction for each promoted family and its corresponding compatibility path |
| 4 | Require a complete plan for unit generation | 0 | Fallback from missing unit-owned name and callable facts during generation |
| 5 | Pass finished declarations and file inputs by value | 4 | Finished-program installation and render-side dependencies on the unit's build state |
| 6 | Separate mapped operand preparation from expansion | 0 | Implicit dependence on `shared_args` for the migrated mapping expansion path |
| 7 | Close the Core phase API | 0 | Production callbacks that can award a phase tag and the proof-display `optimize Fun.id` path |
| 8 | Return loop outcomes with generated declarations | 4 | The per-unit verdict registry for migrated loop paths |
| 9 | Package the prerequisites of a committed loop | 8 | Optional prerequisites and late strategy reconstruction in the migrated machine builders |
| 10 | Give ordinary constant extraction a reconstruction session | 7 | Ambient mutation of the migrated solver and deferred fills |
| 11 | Derive binder views from the declaration schema | 10 | Independently zipped or sliced signature, type and binder lists in the migrated frontend path |

Split PRs 3, 5, 6, 9 and 11 along the internal steps below if they grow beyond a reviewable change. Merge
and measure one slice before generalizing its interfaces. Keep each branch buildable. Use narrowly scoped
agreement checks during migration and delete their compatibility paths when the new producer covers that
family. Public headers, observable behavior, and the order of compiler passes are expected to be stable
for the initial slices. If a later slice intentionally changes generated spelling, isolate that diff and
record which invariant required it.

### PR 0. Restore the baseline and select fixtures

- Update the stale `Callable_abi.decide` call in `move_check_test.ml` with the final `()`. Run the full OCaml
  suite on Rocq 9.3 and OCaml 5.4.1. Keep any unrelated baseline failures as individually named results so
  they can be distinguished from failures introduced by a refactor.
- Capture generated headers and source, pass order, and runtime results for the focused corpus below. For
  calls, record `elab-plan` probes or the elaboration tally reported under `CRANE_TRACE_PIPELINE`. For
  emission, save files from a normal run and from a fresh header-first run with `CRANE_RENDER_TWICE=1`.
  Run the extraction in both cases so cached Rocq outputs cannot stand in for a render.
- Pick one larger existing extraction workload that exercises polymorphic calls or separate extraction.
  Record elapsed extraction time and peak memory on the same machine with the same toolchain and flags.
  Keep a baseline sample and compare repeated runs when a PR adds a traversal or retains a new artifact.

**Done when** the focused checks have reproducible commands and observable outputs, and the OCaml suite
can reach the tests beyond `move_check_test`. [Existing test failure](../unit_tests/move_check_test.ml#L145) ·
[Manifest](../unit_tests/pipeline_manifest.expected) · [Build and test commands](../Makefile) ·
[Tracing switches](Compiler-Pipeline.md#10-checking-tracing-and-layering)

### PR 1. Make a classified operand the unit of call elaboration

1. Change `Elaborate.classify` to produce an operand with its role in one source-ordered sequence. Use
   that sequence to construct the private `Elaborated_call.t`. Keep the existing accessors and read-only
   views initially so this diff does not also change the emitters.
2. Derive `regular_params` and the argument views from the same sequence. Preserve the exact treatment
   of dropped positions, excess applications and erased dictionaries. Preserve the separate ABI order of
   supplied dictionaries. In particular, reversing dictionary order must leave runtime operand order
   and the declaration's parameter positions intact.
3. At ahead-of-time lookup, pair the cached role data with the actual nodes at one checked boundary.
   Preserve the existing occurrence and arity checks. If a cached shape cannot be applied, report the
   lookup outcome explicitly. Keep the existing `at_call` agreement about a callee and its role sequence.
   An ahead-of-time entry still has to be associated with the actual application in its current scope.
4. Remove `Elaborated_call.of_roles` and the wrapper in `Elaborate`. Keep the existing public `Param_pos`
   types. A source operand index and a declared parameter index can coincide in the simplest cases, so
   test an interleaved dictionary, an erased or dropped operand, and an excess operand together.

**Done when** callers can provide only populated operand/role entries, stored call views cannot drift, and
role, dictionary order, parameter indices and generated fixtures agree with the baseline. This PR
changes the representation of classification and can be reviewed before any change in C++ planning.
[Call representation](../src/core_plan/elaborated_call.ml#L30) ·
[Classifier](../src/core_plan/elaborate.ml#L21) · [Existing role tests](../unit_tests/elaborated_call_test.ml)

### PR 2. Make one saturated global-call path consume its plan

Use a narrow eligibility test for the first path. Start with a direct generated global function, known
saturated in Core and in the callable ABI, with exact runtime parameter destinations. Use monomorphic
functions without dictionaries, foreign mappings, generated receivers, or partial or surplus application
for this slice. Include a call in a real function body that survives inlining. Confirm that a representative
operand reaches the new path in a destination-sensitive position before using the pilot to judge coverage.

1. Build on `Calls.lowered_call` immediately downstream of `Calls.lower_call`. Construct one argument
   entry per regular operand with the node, declared `Param_pos`, chosen destination, and any call-specific
   fitting information consumed by `gen_call_args`. Preserve the result representation the call already
   selected, wherever it is authoritative. Use a private constructor with the eligibility check and its
   required facts together. Capture choices that the planner knows before lowering an operand. Keep
   adaptations requiring the synthesized operand type in the consumer, applied against that destination.
2. Change the migrated branch of `Application` to consume these entries in order. Call the existing
   typed expression lowering and coercion functions with the planned slots. In `Position_plan`, skip
   ahead-of-time argument-position reconstruction for this same branch only after the direct walk can
   supply each nested coercion's destination. A nested application, let, or branch still has its own
   type and evaluation context. Keep `Position_plan` for constructor positions and other call families.
3. In checking mode, compare the planned and legacy positions during transition. Compare declared
   position, written C++ type or deduction request, erased/boxed choice, grouping and result facts used by
   this branch. Record which extraction fixtures enter it. Once these agree, remove the redundant legacy
   path for eligible calls. Cases outside the pilot continue through their existing entry points.

**Done when** a real Rocq fixture reaches the plan-only path, each affected argument is lowered against
one selected destination, and no eligible call reaches a compatibility fallback. Generated headers and
runtime results are stable. A decrease in the total fallback count without evidence that the pilot ran
would provide little assurance. [Call construction](../src/core_to_cpp/calls.ml#L2591) ·
[Argument generation](../src/core_to_cpp/application.ml#L165) ·
[Ahead-of-time position walk](../src/core_to_cpp/position_plan.ml#L252) ·
[Call planning tests](../unit_tests/call_planning_test.ml)

### PR 3. Extend call planning by application family

- **Partial and surplus applications.** Keep the callee's grouped parameters, parameters supplied by
  the call, and the callable result's grouping distinct. Represent closure parameters and applications of
  the result in the call plan. Include a partial application whose expected arrows differ from the
  callee's default grouping and an overapplication whose result is itself callable. Promote each family
  only after `partial_global_function_result_flat` and `reduced_call_let_argument_grouping` pass with
  the new path exercised.
- **Local callables, static projections and dictionaries.** Extend the existing plan shape with cases
  that genuinely need distinct data. Carry the lexical representation of a local callable or the already
  selected receiver and dictionary order. Validate role and argument correspondence against the caller's
  ABI using the existing checks. Test rank-2 adaptation and a cross-file method before removing live
  recovery on those paths. [Rank-2 adapter fixture](../tests/regression/rank2_family_argument_adapter)
- **Applications produced during lowering.** Migrate one eta-expansion or lifted helper at a time. Give
  each new application a designated planner using its own scope and destination. Compare the occurrence
  identities that remain valid and mint fresh ones where the application is genuinely new. Delete the
  corresponding fallback after both source-correlated and synthesized calls have explicit construction
  paths. Retain a meaningful ambiguity result at any ahead-of-time lookup that can still legitimately
  encounter different scopes or destinations.

**Done when** each migrated family has a named producer and consumer, every supported synthesized case
can state its provenance, and planner agreement or explicit synthesis accounts for every migrated call.
Measure extraction time and the size and lifetime of any new side index after the first higher-order
slice. [Ahead-of-time lookup](../src/core_plan/elaborate.ml#L967) ·
[Application result typing](../src/core_to_cpp/application.ml#L2595) ·
[Higher-order regression](../tests/regression/local_fix_function_result_nested_twice_typed_fit)

### PR 4. Require complete unit facts at the generation boundary

- Introduce a private complete plan in `Unit_plan.Context` or alongside it in `unit_plan/`. Keep the
  existing incremental context for planning and give the conversion one production caller, after
  `plan_layout` and `elaborate_unit` have produced scope, name, and local/foreign callable facts. Require
  the complete plan in `Emit.Files.generate_ahead`. Preserve an explicit path for single-declaration or
  proof-preview rendering, whose inputs are intentionally smaller.
- Pilot unit-owned inductive naming. Have generation take the computed `Name_resolution.t` directly.
  Preserve the explicit case for an external reference requiring a table lookup. Move callable decisions
  and effective target policy next. Check the representation policy and the reason a concurrency option
  is withheld. Keep the prior-unit naming and ABI data on `Accumulated_plan`, carrying it across separate
  extraction through the existing driver loop.
- Pass required facts to the migrated consumers until their signatures no longer accept partly populated
  data. Remove the corresponding fallback or default where the complete plan now supplies the answer.
  Avoid a conversion that merely relabels the old record and leaves each reader to check completeness.

**Done when** unit generation cannot receive a planning workspace, detached preview still works, and
separate-extraction names and parameter modes match the baseline. [Unit context](../src/unit_plan/context.mli) ·
[Accumulated facts](../src/driver/accumulated_plan.mli) · [Unit driver](../src/driver/extract_env.ml#L1586)

### PR 5. Pass the program, then the file inputs, by value

1. Return the pruned `Unit_program.t` from `finish_ahead` and `generate_ahead` alongside the written Core
   structure. Change the `installed_*` readers used by file layout and demands to take that value. Next,
   pass it through the entity and leaf lookup paths and through standalone declaration display. Keep
   source and generated IDs and the existing finish-once behavior. Remove `install` and the unit-wide
   `find` after the last production reader takes an explicit program.
2. Feed the finished program, resolved generated field types and concepts, layout, and constructor
   aliases into a file preparation step. Have it return the scheduled header and source inputs and their
   shared or per-file demand sets, following today's include policy. Migrate actual demand producers as
   they are identified. Compare the accumulated demands to the old mechanism before deleting an ambient
   producer. Keep helper registration in generation until its consumers have a concrete output to read.
3. Make both renderers consume prepared values and a scoped spelling context. Keep IO, formatting and
   output-path handling in the driver. Keep repeat-render and render-order checks during the migration.
   Where emit-time checking still needs a record of emitted entities, give it an explicit result from
   each render. Move `record_ahead` state only when the corresponding generation artifact owns its
   entity list.

**Done when** finished declaration lookup receives its unit as an argument, both render orders produce
byte-identical corresponding files, repeated rendering produces the same output, and the focused headers
compile in isolation. Check a separately extracted dependency and a record or wrapper with lifted helpers.
[Finishing and ahead-of-time generation](../src/emit/files.ml#L1739) ·
[Installed unit API](../src/cpp_passes/unit_program.mli#L197) ·
[Header demand analysis](../src/cpp_passes/demands.mli) · [Header checks](../scripts/check-headers-standalone.sh)

### PR 6. Make mapped operand expansion receive prepared operands

1. Refactor inside `Shared_args` first. Have the existing walk return an ordered preparation and a
   rewritten expression. Use the same preparation for statements and global initializers. Keep
   `in_stmt` and `in_init` responsible for placement. Preserve `Cpp_ir.Typed.bind`, by-value versus alias
   storage, mutable lvalue requirements, and the initializer lambda's explicit return type. Run the
   function and constant GMP fixtures before introducing an IR constructor.
2. Choose one structured operation family that uses `Structured_operation.folded_splices`. Carry its
   chosen template form, type arguments, and prepared operands through to expansion as one private
   artifact. Ensure the splice analysis and expansion refer to the same conditional folding decision.
   Keep the current phase order while migrating. Expansion of this family should be unavailable for a
   mapped call whose operands have no preparation result. Exclude typed views or legacy text forms whose
   preparation contract is still incomplete from the initial migration.
3. Add a targeted runtime fixture if no existing fixture can distinguish a repeated effectful operand, a
   discarded effectful operand, and a branch that is never taken. Exercise branch-local placement and an
   in-place slot in separate cases. Inspect lifetime and type in emitted code for computed GMP operands,
   and use a block-template test to check the scope of newly named locals.

The first migration covers saturated, pure integer division and remainder mappings with a
structured guard, as used by `Mapping.Std.NatInt`. At evaluation sites visited by `Shared_args`,
operand preparation and foreign expansion use the same folded body. The call retains the
rewritable operands and type arguments, and a lowered-only key identifies the body in a
declaration-local table. The resolved grammar has no inhabitant for that key. Calls under lazy
expressions that the preparation walk skips still use the existing expansion path. Extending
the guarantee to those sites requires branch-local operand placement.

The [operand evaluation regression](../tests/regression/pure_op_hidden_effect/pure_op_hidden_effect.t.cpp)
checks the exact sequence of operand calls for a guarded remainder, a division whose
zero divisor folds away its numerator, and a conditional that skips the remainder.
The [typed mapping access regression](../tests/regression/typed_mapping_access/typed_mapping_access.t.cpp)
checks that in-place operands reach a mutable lvalue, including computed operands that
need materialization. The [block template hygiene regression](../tests/regression/block_template_hygiene/block_template_hygiene.t.cpp)
checks the scope of locals introduced around block results.

**Done when** the two GMP fixtures use the shared preparation, the migrated expansion cannot bypass it,
and the runtime checks establish evaluation count and branch ordering. Preserve the narrow input and
output types for this mapping family before considering similar changes for other finishing passes.
[Shared argument pass](../src/cpp_passes/shared_args.ml) ·
[Structured expansion](../src/cpp_passes/structured_operation.ml) ·
[Finishing order](../src/cpp_passes/pipeline.ml#L200)

### PR 7. Put Core phase construction behind the production schedules

- Move the concrete normalization schedule to a module in `core_plan/`, where the normalization and
  spine operations can already be called. Pass it the existing `Core_plan.Normalize.lowering` services
  from the driver. Give that layer ownership of an abstract normalized artifact with a read-only
  structure and the existing splice information. Pass the artifact from the driver to actual consumers,
  including module selection. Keep phase-preserving partition and module operations alongside that
  artifact, so selecting roots does not rerun normalization. Derive the manifest from the same schedule.
- Keep the grammar freeze in `Core_passes`. Replace `optimize Fun.id` for proof display with a named
  entry from extracted Core to the checked frozen form, and have the normal extraction entry run its
  concrete optimization schedule before it freezes. If `optimized` serves only to authorize freezing
  at that one call site, remove the public optimized tag and keep optimization sequencing private to the
  driver. The front door to normalization still requires a frozen input in both paths.
- Move tests that currently supply fake normalization functions to the validator or replay helper they
  exercise. Make a replay that changes element count or identity report the changed shape before comparing
  fingerprints. Remove the old public phase-awarding callback after the migration.

**Done when** a caller cannot obtain production normalized Core by passing `Fun.id`, proof display and
normal extraction both use deliberate entry points, and the pass manifest retains its expected order.
[Phase API](../src/core_passes/phase.mli) · [Normalize services](../src/core_plan/normalize.mli) ·
[Phase tests](../unit_tests/core_phase_test.ml) · [Proof display regression](../tests/regression/show_extraction_planned)

### PRs 8 and 9. Make loop decisions explicit before committing machines

- **PR 8 begins with the method receiver.** Move the decision represented in `lower_method` into data
  carrying loop identity and a structured outcome. Return keep, decline with a reason, or a selected
  machine input. Record a committed build failure separately so the existing IR checks still catch
  it. Return the emitted declaration and its verification evidence together. Migrate the check for that
  path to consume this evidence, and delete its `Verdicts.record`/`find` dependency. Test the temporary
  receiver decline alongside an out-of-line method that successfully becomes a loop.
- **PR 9 begins with one strategy.** For tail jumps, require the selected loop and a validated mapping
  from Core binders to C++ parameter slots. For frames, extend that pattern with validated resume points,
  entry information and storage decisions. For tail-modulo-cons, validate a constructor path and each
  hole, then make the path nonempty if the producer audit confirms that length zero is the plain jump
  case. Make each remaining strategy its own slice. Preserve the final independent move and borrow
  checks over emitted CppIR.

**Done when** every migrated committed loop has a complete input and carries one outcome through
verification. Unconsumed recursive calls produce a clear invariant failure. Supported declines retain the
same behavior, and a deep-input regression exercises stack use as well as output.
[Method loop lowering](../src/control_to_cpp/lower.ml#L726) ·
[ControlIR](../src/control_ir/term.mli) · [Outcome](../src/control_ir/outcome.mli) ·
[Successful method loop](../tests/regression/loopify_out_of_line_method) ·
[Frame capture](../tests/regression/loopify_frame_captured_gmp_local) ·
[Reuse cursor](../tests/regression/loopify_reuse_cursor_reads_field) ·
[Deep recursion](../tests/regression/deep_tail_recursion_overflow)

### PRs 10 and 11. Make frontend reconstruction and binder layout explicit

- **PR 10 begins at `extract_std_constant`.** Put its deferred fills and associated reconstruction
  state in an owned session. Thread the session through the helper paths that create or consume those
  fills, including constructor applications inside the body. Move meta creation, pending applications
  and skolem scope in a follow-up slice with the same lifetime rules. Keep environment-sensitive Rocq
  registrations where their semantics require them. Bundle the frozen global type index with the program
  across the boundary, preserving one freezer and the relationship between shared cells. Switch backend
  builders needing open annotations to an explicit immutable-annotation supply case by case.
- **PR 11 begins at the ordinary constant signature/body boundary.** Build on `Core.Schema`'s existing
  binder records. Pair source binder identity and role with the Core type and runtime position when each
  exists. Generate the body binder list and source `Core.Signature` view from that checked layout. Keep
  the existing source and scheme position types. Compare the derived signature with the current analysis
  before deleting the parallel `List.chop`/`List.firstn` assumptions. Cover proofs, configured implicits,
  higher-kinded parameters and eta-expanded binders before extending to constructors or mutual fixes.
- **Follow the evidence on type recovery.** After the ordinary constant seam is complete, choose one
  typed-fit allowlist family whose failures arise from missing provenance. Preserve the distinction
  among explicit boxing, deduction and genuinely missing type evidence in the plan. Measure which
  allowlist entries disappear and exercise a legitimate dependent or higher-rank box. Keep this a
  follow-up to the binder migration rather than coupling it to the initial solver move.

**Done when** an ordinary constant's solver state has a clear owner, its frozen types cross into the
backend together, and schema and runtime binder positions are derived from a single layout. Repeat
ordinary and separate extractions in one Rocq process and cover a signature lookup, a proof preview and
an unsuccessful command followed by successful extraction.
[Ordinary constant extraction](../src/rocq_to_core/extraction.ml#L3597) ·
[Schema](../src/core/schema.mli) · [Current global type registry](../src/base/table.ml#L350) ·
[Implicit call sites](../tests/regression/extraction_implicit_call_sites) ·
[Header/source signature parity](../tests/regression/signature_parity_fix) · [State reset](../tests/regression/reset_state)

### Verification to attach to the PRs

Use the repository's supported opam switch. Start with the OCaml tests and dependency rules, then run the
relevant regression aliases below. `--disable-promotion` lets a run verify generated outputs without
promoting them into the working tree. Use a fresh extraction or build directory when collecting render
order outputs or probe counts for comparison. The regression theory already enables `CRANE_CHECK_IR`.

```sh
dune build @unit_tests/runtest
scripts/check-module-deps.sh
DUNE_CACHE=disabled dune build --disable-promotion \
  @tests/regression/partial_global_function_result_flat/runtest \
  @tests/regression/reduced_call_let_argument_grouping/runtest
```

| Change | Focused aliases under `@tests/regression/` | Evidence to include |
| --- | --- | --- |
| Call plans | `partial_global_function_result_flat`, `reduced_call_let_argument_grouping`, `local_fix_function_result_nested_twice_typed_fit`, `rank2_family_argument_adapter` | A fixture reached the new path, agreement by family, and emitted signature and runtime parity |
| Unit planning and rendering | `separate_extraction`, `sep_ext_cross_file_method`, `sep_ext_cross_file_string`, `signature_parity_fix`, `show_extraction_planned` | Both render orders, repeat renders, output diffs, and standalone header compilation |
| Mapping operands | `constant_mapped_operand_spliced_gmp`, `nat_mod_operand_ternary_gmp`, `block_template_hygiene`, `typed_mapping_access` | Correct types and scopes in emitted C++, and observed evaluation count/order in the targeted fixture |
| Loop control | `loopify_receiver_from_temporary`, `loopify_out_of_line_method`, `loopify_frame_captured_gmp_local`, `loopify_adopted_fix_alias_result`, `deep_tail_recursion_overflow` | Expected declines and commits, all taken calls discharged, correct results and bounded stack use |
| Core phases and frontend | `show_extraction_planned`, `reset_state`, `implicit_args`, `extraction_implicit_call_sites`, `dependent_vector_nth` | Stable manifest, valid proof display, equivalent binder layouts and clean repeat extraction |

Each alias ends in `/runtest`. Run the full repository suite at the end of a migration that touches a
shared contract. For cross-file work, also compare a dependent unit's compile and link results. For
performance-sensitive work, record which workload ran, whether code generation actually reran, and whether
the new traversal or retained artifact changes extraction time or peak memory enough to investigate.
[Regression settings](../tests/regression/dune) · [Developer probes](Compiler-Pipeline.md#10-checking-tracing-and-layering)

## First implementation on `joom/rank2-box-planning`

The branch restores the OCaml test baseline, classifies operands with their roles, and reuses planned
argument destinations for a narrow family of saturated monomorphic calls. The `direct-call-plan` probe
identifies calls that consume those destinations. The proof of coverage is the
[direct call regression](../tests/regression/direct_call_argument_plan).

The branch also fixes recovery of whole-boxed callables at flat, multi-argument erased signatures. The
finishing check detects a direct cast that requests a different signature from a visible whole-boxed
producer. The runtime helper adapts this representation when recovering a callable from dynamic storage.
Regression coverage exercises flat binary recovery and the same rank-2 callback at `nat` and `bool`
both directly and through storage. A read does not depend on payload evidence. The cast pass
gives every read of a callable at a signature the boxed form is not stored under the tolerant
caster, which reads the stored signature first and adapts a whole-boxed callable otherwise. That is
right whatever produced the value. Under `CRANE_CHECK_IR`, a direct cast at such a signature is
now a violation for any producer, not just a visible one, and none occurs across the corpus.
Regressions read boxed callables through a local, a record field and a dependent pair, both in one
file and from a separately extracted file. The separate case exposed a planning disagreement:
generation counted the constructor type of a match that destructures a flat struct, which the
printer never writes, so it planned the file as naming `Specif`. Demands now counts a constructor
type only where the printer writes it. Evidence that a producer stored exactly the signature read
would only let such a read use the strict cast, which is an optimisation, not a correctness gap.
[Boxed callable reads](../tests/regression/boxed_callable_evidence) ·
[Across files](../tests/regression/sep_ext_boxed_callable)
[Boxed callable regression](../tests/regression/id_any_cast_flat_fn) ·
[Rank-2 callback regression](../tests/regression/rank2_box_variable_at_quantifier)

The first higher-order slice pairs each generated closure parameter with the expression passed to the
callee. Global partial application splits those pairs between arguments that finish filling the callee
and arguments that apply its result. It builds the closure groups from the destination's arrows.
[Global partial application](../src/core_to_cpp/application.ml) ·
[Partial global result regression](../tests/regression/partial_global_function_result_flat)

Static instance projections now plan the receiver and pair each value operand's source position with
its instantiated parameter type. Expression dispatch passes the selected projection to lowering once.
Lowering uses the planned operands for argument destinations, including calls through an applied
instance. Partial projections still plan the application introduced inside their eta-expanded body.
[Projection planning](../src/core_plan/query.ml) ·
[Projection lowering](../src/core_to_cpp/application.ml)

Singleton dictionary dispatch now lowers from one plan carrying the selected receiver and method,
written template arguments, surviving operands, and result representation. It reuses Core's method
selection and the existing carrier substitution. The regression exercises both a polymorphic method
with a value argument and a nullary polymorphic method.
[Singleton method regression](../tests/regression/singleton_class_poly_method)

Local callable lowering now takes one reading of the callee's binder and occurrence, including reads
wrapped in a coercion, box, or lambda-group barrier. It pairs each surviving operand with both its
instantiated parameter, used for adaptation, and the declaration evidence used to construct the
operand. When a parameter is absent, the operand stays in the plan so arguments applied to the
callable result are preserved. [Local callable lowering](../src/core_to_cpp/application.ml)

Calls introduced when eta-expanding a partial static projection now get a fresh global-use occurrence
marked as generated. Elaboration uses the new call's lexical scope and destination, with separate
accounting from a source call the ahead-of-time walk missed. The static projection producer was
migrated first. The other producer that extends an existing application, a lambda body given back
the binders its slot's type wants, now does the same when the body's head is a global. A full
census found no other call that reached the arity-based compatibility path, so it was deleted. The
per-call fact lookups (static projections, closed instances, closed heads and member templates)
also answer a call lowering generated by synthesizing it where it stands. A singleton class's
instance, written as a fixpoint, has its method substituted for its self-reference once per
fixpoint, so the walk and emission read the same calls. Before, each substituted the method again,
and the walk's calls had occurrences emission never saw. With those two sources gone, a full census
found no source call that emission reached without a plan, so live recovery at emission is removed.
A source call, instantiation or node fact without a plan from the unit's walk is now an anomaly
instead of being recomputed. Planning and walk-less previews still compute their answers. [Global-use API](../src/core/global_use.mli) ·
[Elaboration test](../unit_tests/elaborated_call_test.ml)

File generation and single-declaration previews now require a planned unit. Its constructor takes name
classification, scope layout, and call elaboration as inputs, verifies that local callable planning ran,
and builds the foreign and projection ABI plans. Generation binds the unit context and elaboration
together. The unit's name classification now scans every inductive its structure declares, including
those in functor bodies and module-type signatures. A lookup answers with the unit's classification or
an explicit `External` case for an inductive another unit or library declares, which is the only case
read from the tables. Before a unit is planned, as in a detached preview, every reference takes the
`External` path. [Planned unit API](../src/unit_plan/context.mli) ·
[Generation entry points](../src/emit/files.mli)

A unit's configuration now stores its effective runtime policies. `Base.Table.unit_config` reads the
`NonAtomicRc` and `SingleThreaded` requests and `CRANE_COUNT_RC` once, applies the concurrency
restriction there, and records each request it withheld. The record is private, so no other code
can build a configuration that skips the restriction. Generation, the printer and the header preamble
read the stored answers, and the withheld-request warnings read the recorded list. A detached
preview builds a single-threaded configuration from the requests in effect when it runs. Only the
program-wide ownership summary still reads the raw `NonAtomicRc` request, because it is settled
before any unit's concurrency is decided.
[Unit configuration](../src/base/table.mli)

Whole-unit generation returns the pruned Core structure and finished C++ program together.
File dependency discovery, custom mapping discovery, function-read planning, promoted imports and
each renderer's initializer-order check read that program explicitly. Individual declaration lookup,
reverse-order finishing checks, and standalone previews now use the supplied program too. Its entry
point travels with the declarations. [Finished program API](../src/cpp_passes/unit_program.mli) ·
[File generation](../src/emit/files.mli)

Each whole file now has an abstract prepared value containing its scheduled, resolved C++ AST,
spelling context, and forward-declaration set. The driver prepares the header and implementation before printing either, and the
leaf writer uses the prepared spelling context directly. Repeat rendering checks both the prepared AST's
printer and preparation followed by printing.
[Prepared file interface](../src/emit/files.mli) · [Backend hooks](../src/emit/backend.ml)

Generation now returns the shared header requirements derived from finished declarations, module-type
concepts and record field types. The preamble consumes that list directly. Under `CRANE_CHECK_IR`,
a scoped observer independently checks the requirements against C++ spelling, including repeated
renders. A nested observer restores the outer observer on exit. The pipeline no longer needs a
header-demand reset step. [Header requirements](../src/cpp_passes/demands.mli) ·
[Scoped observations](../src/base/table.mli)

Each prepared file carries its own entity-use observations under `CRANE_CHECK_IR`. The driver combines
the header and implementation observations to check them against generation, and compares each file's
observations independently on repeated preparation. The scoped observer keeps planning and preview
walks out of the finished files' checks. [File preparation](../src/emit/files.mli) ·
[Entity-use checks](../src/cpp_passes/unit_program.mli)

Finishing now takes one generation value containing entities, lifted helpers, jobs and the entry-point
request. It checks duplicate helper identities while packaging the generation. The lowering context
collects entry-point requests only for the current generation walk. Neither entity registration nor
entry-point selection needs a separate unit reset. [Generation API](../src/cpp_passes/unit_program.mli)

Mapped operand preparation now returns ordered statements and the rewritten expression together.
Statements place that preparation at the existing evaluation site. A global initializer uses the same
preparation inside a lambda with the global's declared return type. The pass distinguishes value
storage from a reference binding and applies the same splice rules in both positions.
[Operand preparation](../src/cpp_passes/shared_args.ml)

The normalized program is now a `Core_plan.Normal_form.t`, made only by running the module's own
schedule over a frozen program. `Core_passes.Phase` keeps the grammar freeze and no longer has an
`optimized` tag or callbacks that award a phase. Normal extraction runs the Core passes before
freezing, and proof display freezes its term as extracted. Under `CRANE_CHECK_IR`, the replay check
reports a change in the top-level elements before it compares fingerprints, and the phase tests
exercise that validator directly. [Normalized program](../src/core_plan/normal_form.mli) ·
[Phase API](../src/core_passes/phase.mli)

Method loop lowering now chooses before it builds. `choose_method` returns no planned loop, a
supported decline with its reason, a committed loop the method's parameters cannot be placed in, or
the selected machine input. Each generated method, top-level function and lifted helper carries a
`Control_ir.Outcome` in place of its bare loop field: lowered, kept, declined, a failure after
commitment, or never considered. The control check reads that outcome from the declaration it
checks. A local fixpoint's lambda carries its outcome in its fixpoint record. A machine that adopts
a kept fixpoint rebuilds the lambda and keeps that record, so the outcome reaches the check. The
per-file verdict registry is gone.
[Outcome](../src/control_ir/outcome.mli) · [Method lowering](../src/control_to_cpp/lower.ml)

A committed loop is now built from a plan whose C++ parameter slots are checked against the loop:
each slot stands for one of the loop's parameters, and no two slots stand for the same one. The plan
carries a strategy-specific input. A tail loop has its Continue moves, a loop tail modulo cons has
its reuse cursor, and a frame machine has the one further loop that enters it. A machine entered by
more than one loop has no plan. The builders no longer receive options that apply only to another
strategy. A `Continue_into` holds a nonempty chain of cells, since a turn that builds no cell is a
plain `Continue`. A cell is made through `Control_ir.Term.cell`, which checks that the hole is one
of the constructor's argument positions. [Loop plans](../src/control_to_cpp/lower.ml) ·
[ControlIR](../src/control_ir/term.mli)

Ordinary constant extraction now owns a reconstruction session. The session holds the constant's
own binder count and the fills deferred for open constructor type parameters, and term extraction
receives it as an explicit argument. The constant solves its session's fills when its body is
extracted. A value extracted inside a type and a term shown by proof display each get a session
of their own, so no global list of fills remains. The metavariable counter, the pending
applications and the skolem scope are now one `Base.Core_util.Supply` value, which each
definition's extraction starts fresh. Freezing returns the frozen type index together with the
program, both frozen by one freezer, and hands the program the supply its extraction ended with.
Normalization reads callee types from that index and draws its open annotations from that supply
explicitly. The backend builders that mint open annotations now take that supply as an argument:
`Copy`, when normalization copies a continuation into branches or recursion analysis splices a
partner's body, and instance method preparation, which reads it from the lowering context's
program facts. The driver also installs the frozen program's supply around normalization and
lowering, so the type helpers shared with reconstruction (`apply_core_type` at an open head) draw
from it even if a frontend extraction runs in between. A constancy test that minted a placeholder
just to compare it now checks without minting. `repeat_extraction_supply` runs a declaration
lookup, a failed extraction, a proof preview, an ordinary extraction, a separate extraction of the
same library and another lookup in one Rocq process, and runs the C++ both extractions produce. The driver also installs the program's frozen index for the same extent, and
`Base.Table.find_type` answers from it, so backend readers of declaration types read the types
that crossed with the program. A reference the index lacks still falls back to the table.
[Constant extraction](../src/rocq_to_core/extraction.ml) · [Phase API](../src/core_passes/phase.mli)

An ordinary constant's body is extracted under one binder layout. `body_layout` pairs each
lambda the body binds with its Core arrow, its signature entry and the declaration schema's binder
at the same position once. The signature, the type environment, the binder names and the expunged
term are read from that layout instead of separately chopped and zipped lists. Under
`CRANE_CHECK_IR`, each binder's role is checked against the schema's role, and the regression
suite reports no disagreement. The eta-expansion of a partially applied constructor or constant
pairs each added binder's resolved type with its signature entry once (`eta_binders`), and
splits that one list where the context's arity requires. A local mutual fixpoint builds each
member's name, type and body as one record. A clean census under `CRANE_PROBE` found 14
typed-fit allowlist entries no longer hit; they were removed, leaving 62. The remaining entries
are reconstruction defects that binder provenance alone does not remove, mostly erased handlers
and higher-kinded carriers. [Constant extraction](../src/rocq_to_core/extraction.ml) ·
[Schema](../src/core/schema.mli)

## Checks performed for this review

- On the repository's Rocq 9.3.0 and OCaml 5.4.1 toolchain, the module dependency script passed. Eight
  focused OCaml tests passed covering Core phases, call elaboration and planning, callable ABI, ControlIR
  lowering, unit programs, foreign templates, and mapping terms. The executable pipeline manifest matched
  the checked-in manifest.
- The Rocq-to-C++ `runtest` aliases passed for `partial_global_function_result_flat` and
  `constant_mapped_operand_spliced_gmp`. Both exercise current code paths discussed above.
- While writing the implementation plan, `show_extraction_planned`,
  `reduced_call_let_argument_grouping`, `sep_ext_cross_file_method` and `loopify_receiver_from_temporary`
  also passed on the same toolchain.
- The full `@unit_tests/runtest` target stops at the existing call to `Callable_abi.decide` in
  `move_check_test.ml`. Its final `()` argument is missing, so the test passes a partially applied function
  to `convention_violations`.
  [Test call](../unit_tests/move_check_test.ml#L145) ·
  [ABI function signature](../src/core_plan/callable_abi.mli#L286)
