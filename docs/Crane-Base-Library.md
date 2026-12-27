# Crane Base Library

Crane ships a library of mappings, effect definitions and C++ runtime headers
in [`theories/`](https://github.com/bloomberg/crane/tree/main/theories), built
as the Rocq library `Crane`.

- `Extraction.v` loads the plugin: `From Crane Require Extraction.`
- `Mapping/` maps Rocq types and operations to C++. Every file there is a
  [typed mapping](Reference-Manual.md#typed-mappings) and activates on
  `Import`.
- `Monad/` has interaction trees, the `ST` and `STM` monads and their facts.
- `Effect/` defines the effects: one file each, with its events and
  operations and, where the flavours agree on it, the C++ they extract to.
- `Mapping/Std/` and `Mapping/BDE/` choose the flavour: `Mapping.Std.File`
  makes `Effect.File` extract to the standard library, `Mapping.BDE.File` to
  BDE. The integer mappings (`NatInt`, `NInt`, `ZInt`) and the mappings of
  `Utils.Strings` and `External` are there too.
- `Model/` has the pure models of the effects and the rules to prove
  programs on them correct. It is never extracted.
- `Utils/` has operations on strings, and facts and functions on lists.
- `External/` declares C++ types used through axioms (vectors, string views),
  as typed mappings.
- `cpp/` and `cpp_bde/` hold the header-only C++ runtime that generated code
  includes.

Activation follows Rocq's imports. `From Crane Require Import Mapping.Std.`
activates the standard mappings; a bare `Require` loads the file without
activating them. A file that imports two mappings of the same type (say
`Mapping.Std.NatInt` and `Mapping.NatGMP`) gets an ambiguity error naming
both instances at extraction.

---

## Mappings

The tables give each file's C++ types; the operations listed are mapped to
native C++ arithmetic or library calls instead of being extracted from their
Rocq definitions.

### Choosing a flavour

| Import | Types |
| --- | --- |
| `Mapping.Std` | standard library: `option`, `prod`, strings, primitive integers and floats |
| `Mapping.BDE` | the same with BDE (`bsl::`) types |
| `Mapping.Std.NatInt`, `Mapping.Std.NInt`, `Mapping.Std.ZInt` | `nat`, `N`/`positive`, `Z` as machine integers (bounded; for prototyping) |
| `Mapping.BDE.NatInt`, `Mapping.BDE.NInt`, `Mapping.BDE.ZInt` | the same, BDE flavour |
| `Mapping.NatGMP`, `Mapping.NGMP`, `Mapping.ZGMP` | arbitrary precision with GMP's `mpz_class` |
| `Mapping.Real` | axiomatized reals as `long double` |
| `Mapping.AsciiChar` | `ascii` as `char` |
| `Mapping.DequeList` | `list` as `std::deque` |

Without a list mapping, `list` and every other inductive are generated as
C++ types (`List<A>`, a value type holding a `std::variant`).

### `Mapping/Shared.v`

Shared by every flavour; exported by `Std` and `BDE`.

| Rocq | C++ |
| --- | --- |
| `bool` | `bool` |
| `sumbool A B` | `bool` |
| `unit` | `std::monostate` |
| `PrimArray.array A` | `persistent_array<A>` (`persistent_array.h`, copy-on-write) |

Operations: `negb`, `andb`, `orb`; `PrimArray.make`, `get`, `default`,
`set`, `length`, `copy`.

### `Mapping/StdCore.v` and `Mapping/Std.v`

`StdCore` maps everything but strings; `Std` exports `StdCore` and adds the
string mapping. Both set `Crane StdLib "std"`.

| Rocq | C++ |
| --- | --- |
| `option A` | `std::optional<A>` |
| `prod A B` | `std::pair<A, B>` |
| `PrimInt63.int` | `int64_t` holding 0..2^63-1 |
| `PrimFloat.float` | `double` |
| `PrimString.char63` | `int64_t` (`char63` is `int`; `get` reads a byte as 0..255) |
| `PrimString.string` (`Std` only) | `std::string`, with a `std::string_view` read view |

- `fst` and `snd` borrow their component: a `let` binding one out of a pair
  binds it by `const` reference.
- `PrimInt63`: `add`, `sub`, `mul` (wrapping, computed unsigned and masked
  to 63 bits), `div`, `mod` (Rocq's `x / 0 = 0`, `x mod 0 = x`), `eqb`,
  `ltb`, `leb`, `land`, `lor`, `lxor`, `lsl`, `lsr`, `asr`, and the
  primitives `crane_int63.h` implements after Rocq's kernel: `mulc`, `divs`,
  `mods`, `ltsb`, `lesb`, `addc`, `addcarryc`, `subc`, `subcarryc`,
  `diveucl`, `diveucl_21`, `addmuldiv`, `compare`, `compares`, `head0`,
  `tail0`.
- `PrimFloat`: `add`, `sub`, `mul`, `div`, `opp`, `abs`, `sqrt`, `eqb`,
  `ltb`, `leb`, `of_uint63`, `classify`, `compare`, `normfr_mantissa`,
  `frshiftexp`, `ldshiftexp`, `next_up`, `next_down`, each written with
  `<cmath>` in the mapping.
- `PrimString`, each written with `std::string`/`std::string_view` in the
  mapping: `length`, `cat` (cut to `max_length`, as
  in Rocq), `get` (the byte, unsigned), `make` (length clamped to
  `max_length`), `max_length` (16777211), `compare`, `sub`.

A generated function that only reads a string (passes it to `length`, `get`,
`sub`, or to a function that only reads it) takes `std::string_view`; one
that keeps, returns, stores or matches it takes `const std::string&` (or
`std::string` when it owns it); a function returning a string returns
`std::string`. A string literal passed as a view is the view of the literal.

### `Mapping/BDE.v`

The `Std` descriptors with BDE spellings. Exports `Shared`; sets
`Crane StdLib "BDE"`.

| Rocq | C++ |
| --- | --- |
| `option A` | `bsl::optional<A>` |
| `prod A B` | `bsl::pair<A, B>` |
| `PrimString.string` | `bsl::string`, with a `bsl::string_view` read view |
| `PrimInt63.int` | `int64_t` (masked as in `Std`) |
| `PrimFloat.float` | `double` |
| `PrimString.char63` | `int64_t` |

The same operations as `Std`. BDE builds compile as C++20, so the BDE runtime
avoids C++23/26 features (`crane::unreachable` instead of
`std::unreachable`, named instead of repeated `_` structured bindings).

### Numbers

| File | Maps | C++ type | Exports |
| --- | --- | --- | --- |
| `Mapping/Std/NatInt.v` | `nat` | `uint64_t` | `Std` |
| `Mapping/BDE/NatInt.v` | `nat` | `unsigned int` | `BDE` |
| `Mapping/Std/NInt.v` | `positive`, `N` | `unsigned int` | `Std` |
| `Mapping/BDE/NInt.v` | `positive`, `N` | `unsigned int` | `BDE` |
| `Mapping/Std/ZInt.v` | `Z` | `int64_t` | `NInt`, `NatInt` |
| `Mapping/BDE/ZInt.v` | `Z` | `int64_t` | `NIntBDE`, `NatIntBDE` |
| `NatGMP.v` | `nat` | `mpz_class` | `Std` |
| `NGMP.v` | `positive`, `N` | `mpz_class` | `Std` |
| `ZGMP.v` | `Z` | `mpz_class` | `NGMP`, `NatGMP` |

Each type mapping declares its numerals, so a constructor chain is written as
one literal (`UINT64_C(3)` for `nat` under `NatInt`). Operations:

- `nat`: `Nat.add`, `mul`, `div`, `modulo`, `double`, `pred`, `sub`, `max`,
  `min`, `eqb`, `ltb`, `leb`, `compare`, `PeanoNat.Nat.eq_dec`, and in the
  machine-integer files `Nat.iter`. The files also declare
  `nat_of_int : int -> nat` and `string_of_nat : nat -> string` (axioms with
  mapped implementations).
- `positive` and `N`: `add`, `sub`, `mul`, `succ`, `pred`, `eqb`, `ltb`,
  `leb`, `compare`, `eq_dec`, `min`, `max`; for `N` also `div`, `modulo`,
  `double`, `succ_double`; `N.of_nat`, `N.to_nat`, `Pos.of_nat`,
  `Pos.to_nat`.
- `Z`: `add`, `sub`, `mul`, `div`, `modulo`, `opp`, `abs`, `succ`, `pred`,
  `eqb`, `ltb`, `leb`, `gtb`, `geb`, `compare`, `eq_dec`, `min`, `max`,
  `of_nat`, `to_nat`, `of_N`, `to_N`, `abs_N`.

The machine-integer mappings are bounded where Rocq's numbers are not:
arithmetic wraps and conversions truncate past the C++ type's range. The
wrap is two's complement modulo 2^64 for `Z` and never undefined behaviour:
`Z.abs (-2^63)`, `Z.opp (-2^63)` and `Z.div (-2^63) (-1)` are `-2^63`, and
`3100000000 * 3100000000` is negative (`tests/regression/z_abs_min`,
`z_div_min`, `z_arith_overflow`). Use them only where values provably fit,
or use the GMP files (link with
`-lgmpxx -lgmp`). An exact mapping of `nat` to
`boost::multiprecision::cpp_int` is an example in
`tests/regression/typed_mapping_exact_numbers/`, not a shipped file.

### `Mapping/Real.v`

Maps `R` to `Real` (`crane_real.h`, a `long double`). Exports `Std` only: it
does not choose a representation for `Z`, `N` or `positive`. Programs that
use `INR`, `IZR`, `IPR` or `IPR_2` import an integer flavour too
(`From Crane Require Import Mapping.Std.ZInt Mapping.Real.`).

Operations: `R0`, `R1`, `Rplus`, `Rmult`, `Ropp`, `Rinv`, `Rminus`, `Rdiv`,
`Rabs`, `Rsqr`, `Rmax`, `Rmin`, `pow`, `sqrt`, `sin`, `cos`, `tan`, `asin`,
`acos`, `atan`, `PI`, `Rle_dec`, `Rlt_dec`, `Req_EM_T`, `INR`, `IZR`, `IPR`,
`IPR_2`, `Rabst`, `Rrepr`. The constructive real modules
`Rdefinitions.RbaseSymbolsImpl` and `Rdefinitions.RinvImpl` are skipped.

### `Mapping/AsciiChar.v`

Maps `Ascii.ascii` to `char` (as OCaml's `ExtrOcamlString` does), so
comparing two characters is one instruction instead of a conversion through
`N`. The constructor packs eight `bool`s; a match unpacks them. Maps
`Ascii.compare`, `Ascii.eqb` and `Ascii.ascii_dec`. Exports `Shared`, whose
`bool` its constructor and projections are written against.

### `Mapping/DequeList.v`

Opt-in: maps `list A` to `std::deque<A>` instead of the generated
`List<A>`, for programs that index or work at both ends. A deque copies
every element, so it is read by `const` reference, and a match copies the
tail, so a head-tail recursion over a deque is quadratic. Maps `length`,
`app`, `List.map`, `List.rev`, `List.filter`, `List.fold_right`,
`List.fold_left`, `List.forallb`, `List.flat_map`, `List.concat`,
`String.list_ascii_of_string`, `String.string_of_list_ascii`.

---

## Effects

All effects are built on interaction trees (ITrees).  The tree is configured
with `Crane Extract Monad` and `Crane Extract Skip`; its type, the event
families and the smart constructors are typed mappings (`TypeMapping`,
`OperationMapping`, `event_family`), active where the effect module is
imported. An effect is defined once, in `Effect/`: its events, operations and the
C++ both flavours share. The flavour files (`Mapping/Std/IO.v` for the standard library,
`Mapping/BDE/IO.v` for BDE) re-export them with C++ mappings.

### ITree modes

Import one of the two (they are exclusive):

```coq
From Crane Require Import Monad.ITree.          (* erased mode, the default *)
From Crane Require Import Monad.ITreeReified.   (* reified mode *)
```

- **Erased** (`Monad/ITree.v`, re-exports `ITreeBase.v`): `itree E R`
  extracts to `R`. `bind` becomes sequential statements, `Ret` the value, and
  events are dispatched by the smart constructors' mappings. Use it when the
  program only runs effects. Provides `itree`, `bind`, `Ret`, `Tau`, `Vis`,
  `trigger`, `hoist`, and the notations `e1 ;; e2` and `x <- c1 ;; c2`.
  An action is run where it is written, or passed around suspended
  (`stateT S (itree E)`), so no tree is left: a program that inspects one (a
  match on `observe t`), interprets one (`interp`, `interp_state`, `mrec`) or
  joins handlers for that (`case_ h1 h2`) is refused. A handler by itself is
  an ordinary function, and `case_` at functions is accepted.
- **Reified** (`Monad/ITreeReified.v`): `itree E R` extracts to
  `std::shared_ptr<ITree<R>>` (`crane_itree.h`); `bind` is a call, `Ret`,
  `Tau` and `Vis` are constructors, and `observe` can be matched. Use it for
  CoFixpoint servers, interpreters and schedulers that inspect the tree. A
  function named `main` returning an `itree` is extracted as `_main` with a
  wrapper that runs it.

### `Effect/IO.v`, with `Mapping/Std/IO.v` and `Mapping/BDE/IO.v`

Console (`consoleE`): `print`, `print_endline`, `get_line`. Files (`fileE`):
`read`, `write_file`, `append_file`, `file_exists`, `remove_file`. Shared
definitions in `Effect/IO.v`.

### Operations that say whether they could

An operation that can fail and does not say so has a twin that does, named
after it with `try_`. The first answers with something harmless, as an empty
string, or ends the program; the second with `None` or `false`.

| Module | Operation | Where it cannot |
| --- | --- | --- |
| `Mapping/Std/IO.v` | `try_get_line` | `None` at the end of the input |
| | `try_read` | `None`: no file, a folder, or more bytes than a `string` holds |
| | `try_write_file`, `try_append_file`, `try_remove_file` | `false` |
| `Mapping/Std/Dir.v` | `try_list_directory` | `None`: no directory, or more than 65536 names |
| | `try_current_path` | `None` |
| `Mapping/Std/Path.v` | `try_canonical`, `try_relative`, `try_absolute` | `None` |
| `Mapping/Std/Env.v` | `try_set_env`, `try_unset_env` | `false`, as for a name with `=` |
| `Mapping/Std/TempFile.v` | `try_create_temp_file`, `try_create_temp_dir` | `None`, not an exception |

```coq
(* Print every line of the input, the empty ones too. *)
Definition copy_lines : itree consoleE unit :=
  ITree.iter (fun _ : unit =>
    line <- try_get_line ;;
    match line with
    | Some s => print_endline s ;; Ret (inl tt)
    | None => Ret (inr tt)
    end) tt.
```

The models of the effects have them too, and `tests/regression/failures` proves
programs with them correct.

### `Monad/STM.v`

Software transactional memory, implemented by `stm_adapter.h` over
`crane-stm/` (one module for both flavours: the runtime spells its functions
alike). It follows `ST`: a program is written against an abstract
`STM.TVars`, a class holding only the type `STM.tvar` of TVars, and the
runner takes it polymorphic in them,
`STM.run : (forall R : STM.TVars, itree (STM.runStmE R V +' E) A) -> itree E A`,
so a program cannot forge a TVar, take one apart or return one from the run.
Values of different types share the TVars through `ST`'s codes: a TVar
holding `A` is stored at the code an `ST.Code V A` instance gives it
(`ST.code_const` where all TVars hold one type), so no operation takes a code.
A transaction is an `itree (STM.stmE R V) A`: `STM.new_tvar a`,
`STM.read_tvar`, `STM.write_tvar`, `STM.modify_tvar`, `STM.retry`,
`STM.or_else`, `STM.check`; a program runs one with `STM.atomically` (an
`STM.runStmE R V` event) and makes a TVar outside any with `STM.new_tvar_io`.
A TVar is `stm::TVar<A>`; the class and the codes take no C++ argument, and
`STM.run_cpp` runs a program at `STM.cpp_tvars` in place. Require it
qualified. `STM.run` is the reference model over `ST`'s store (`ST.mem`),
TVars at `STM.model_tvars` being locations; `Monad/STM/` holds models of
concurrent transactions (write log, single global lock, atomic transactions,
TL2), all giving `retry` and `or_else` the meaning of `STM.run_transaction`,
with computed serializability tests (`STMTests.v`).

### `Effect/Thread.v`, with `Mapping/Std/Thread.v` and `Mapping/BDE/Thread.v`

`thread` (a `std::shared_future<void>` from `std::async`: copyable, joinable
from any copy, the last copy waiting for the thread), `spawn`,
`join`, `sleep` (milliseconds), `run_conc`. `concE` composes `threadE` with
`consoleE`. Shared definitions in `Effect/Thread.v`.

### `Effect/Par.v`, with `Mapping/Std/Par.v` and `Mapping/BDE/Par.v`

Futures: `future B`, `async`, `get_thread` (`.get()`), `run_par`. Shared
definitions in `Effect/Par.v`.

### Clock, directories, environment, paths, temporary files

| Module | Operations |
| --- | --- |
| `Mapping/Std/Clock.v` / `Mapping/BDE/Clock.v` | `steady_now`, `system_now`, `now` (milliseconds as `int`) |
| `Mapping/Std/Dir.v` / `Mapping/BDE/Dir.v` | `create_directory`, `remove_directory`, `list_directory`, `current_path` |
| `Mapping/Std/Env.v` / `Mapping/BDE/Env.v` | `get_env`, `set_env`, `unset_env` |
| `Mapping/Std/Path.v` / `Mapping/BDE/Path.v` | `canonical`, `relative`, `absolute`, `is_directory`, `is_regular_file` |
| `Mapping/Std/TempFile.v` / `Mapping/BDE/TempFile.v` | `create_temp_file`, `create_temp_dir` |
| `Mapping/Std/Args.v` / `Mapping/BDE/Args.v` | the program's arguments, below |
| `Mapping/Std/File.v` / `Mapping/BDE/File.v` | byte-level reading and editing of open files, below |
| `Mapping/Std/Net.v` / `Mapping/BDE/Net.v` | connections over TCP, below |
| `Mapping/Std/Random.v` / `Mapping/BDE/Random.v` | random numbers, below |

Each is defined in `Effect/` and mapped in `Mapping/Std/` and `Mapping/BDE/`.

### `Effect/Args.v`, with `Mapping/Std/Args.v` and `Mapping/BDE/Args.v`

`get_arguments` is the list of the program's arguments, without its name, and
`program_name` the name it was started by (`argsE`).

```coq
Definition main : itree (argsE +' consoleE) unit :=
  arguments <- get_arguments ;;
  print_endline (PrimString.cat "hello, " (List.hd "world" arguments)).
```

Where the module is loaded, the C++ `main` that Crane makes is an
`int main(int argc, char **argv)` that records the arguments first
(`crane_args.h`). A `main` written by hand has to do that itself:

```cpp
crane::arguments.assign(argv, argv + argc);
```

### Models of the effects

Each of these (not extracted) gives the events of a module above their effect
on a pure `world`, for proving programs correct as
[below](#effectfilev-with-mappingstdfilev-and-mappingbdefilev) for files.

| Module | World |
| --- | --- |
| `Model/Console.v` | the input not yet read, and all that was printed |
| `Model/Clock.v` | what both clocks show, and how much passes between two events, which is any amount; `sleep` lasts at least as long as asked |
| `Model/Env.v` | the variables and their values |
| `Model/Args.v` | the command line, which nothing changes |
| `Model/Dir.v`, `Model/DirSpec.v` | the files and folders of `Model/File.v`, for `Effect/Dir.v`, `Effect/Path.v` and `Effect/TempFile.v` |

Where systems differ, or the C++ throws, the model promises nothing, and no
theorem can be proved of a program that gets there: a variable's name with `=`
in it, `create_directory` through `..` in a folder it just made, removing the
current folder. The order a folder is listed in and the names of temporary
files are up to the world. Waiting for a thread (`join`) is not modelled, nor
are symbolic links, names that differ only in case, and other processes. The
folder models describe the standard library's flavour; `Mapping/BDE/Dir.v` uses
`bdls::FilesystemUtil`, which may answer differently.

#### Several effects in one program

There is one `spec` (`Model/Spec.v`), and one world with those of all the effects in
it, `Model.System.world`, whose fields are `console`, `clock`, `environment`,
`command_line`, `disk`, `network` and `chance`. A program with any of them is
specified there. `spec_at` goes to a part of the world, where the rules of the
effect apply, and its theorems too: what is proved of a program on files alone
is one step in the proof of a larger one.

```coq
Theorem add_header_correct path header c w :
  Model.Args.arguments (command_line w) = [path; header] ->
  Model.File.contents (disk w) path = Some c -> ... ->
  spec add_header w (fun w' _ =>
    Model.FileSpec.only_changes path (to_list header ++ c) (disk w) (disk w') /\
    Model.Console.output (console w') = Model.Console.output (console w) ++ to_list "added" ++ [10%uint63]).
Proof.
  ...
  apply spec_bind, (spec_at command_line), Model.Args.spec_get_arguments.
  apply spec_bind, (spec_at disk). eapply spec_weaken; [| apply Model.FileSpec.insert_into_file_correct ].
  - ... apply (spec_at console), Model.Console.spec_print_endline. ...
```

`Model/STSpec.v` is about the same `spec`, in a world that is `ST`'s store. That is
not in `Model.System.world`, its types being the program's choice; two worlds
side by side are a pair, with the parts `fst` and `snd`. A world of another
kind takes part by an instance of `Part` for each field and of `Modelled` for
each family of events. `tests/regression/system_model` and
`tests/monadic/global_state` have examples.

`tests/regression/effect_models` proves a program correct in each and runs it;
`tests/regression/dir_model` compares the folder model with a real file system.

### `Effect/File.v`, with `Mapping/Std/File.v` and `Mapping/BDE/File.v`

Open files, read and edited in place. A `file_handle` has one cursor, which
reading and writing both start at and move; it is a shared `std::fstream`,
closed when its last copy is gone. A byte is an `int` from 0 to 255, a run of
bytes a `PrimString.string`, and a position an `int` counted from 0.

| | |
|---|---|
| Open | `open_for_reading`, `open_for_editing`, `open_for_appending`, `create_file`, `create_new_file`, `close_file` |
| Cursor | `position`, `file_length`, `seek_to`, `seek_from_end`, `skip_forward`, `skip_back` |
| Read at the cursor | `read_byte`, `peek_byte`, `read_bytes`, `read_line` |
| Write at the cursor | `write_byte`, `write_bytes` |
| At a position, the cursor staying | `read_byte_at`, `read_bytes_at`, `write_byte_at`, `write_bytes_at` |
| By path | `file_size`, `resize_file`, `copy_file`, `rename_file` |
| Moving what follows, by path | `insert_into_file`, `delete_from_file` |

```coq
From Corelib Require Import PrimInt63 PrimString.
From Crane Require Import Mapping.Std Monad.ITree Mapping.Std.File.
Import ITreeNotations.
Local Open Scope itree_scope.

(* Set the version byte, the fifth of the file, unless it is newer. *)
Definition upgrade (path : string) : itree fileHandleE bool :=
  opened <- open_for_editing path ;;
  match opened with
  | None => Ret false
  | Some f =>
    version <- read_byte_at f 4 ;;
    match version with
    | Some v => if PrimInt63.ltb v 2 then write_byte_at f 4 2 else Ret false
    | None => Ret false
    end
  end.
```

Writing overwrites, and extends the file past its end; `insert_into_file` and
`delete_from_file` move the bytes that follow, in place and a block at a time.
Nothing raises an error: an operation that can fail answers `None`, `false` or
a shorter string, and the handle stays usable. A write that has returned is in
the file, so each one is a system call; reading is buffered. The events are
`fileHandleE` and, for the operations by path, `fileSystemE`.

`Model/File.v` and `Model/Model.FileSpec.v` (not extracted) are for proving such programs
correct. The model gives each event of `fileHandleE`, `fileSystemE` and
`Mapping/Std/IO.v`'s `fileE` its effect on a `world`, a plain value holding the files and
the open handles. What is not about files is in `Model/Spec.v`, for any world: a
family of events joins by an instance of `Modelled`.
`spec t w Q` says that `t`, run in `w`, ends in a world and with a result
satisfying `Q`; a proof follows the program, by `spec_bind`, `spec_ret`,
`spec_iter` (a loop) and a rule for each operation, or `spec_perform` for any
event. `spec_exec` proves it by running the program inside Rocq.

```coq
Theorem insert_into_file_correct path n s w c :
  contents w path = Some c -> Forall char63_valid c ->
  nat_of n <= length c -> (Z.of_nat (length c + length (to_list s)) < Uint63.wB)%Z ->
  spec (insert_into_file path n s) w (fun w' inserted =>
    inserted = true /\ only_changes path (insert (nat_of n) (to_list s) c) w w').
```

Files are in a tree of folders, and a path leads through it as the system has
it, `.`, `..` and the current folder included. The model leaves out failures of
the machine (no space, no permission), other processes and symbolic links.
`tests/regression/file_model` has examples, and
checks the model against real files.

### `Effect/Net.v`, with `Mapping/Std/Net.v` and `Mapping/BDE/Net.v`

Connections over TCP (`networkE`). `connect` answers with a `connection`,
`listen_on` with a `listener`, and `accept` with the connection of whoever
came. The C++ is POSIX sockets, a handle a shared descriptor that closes with
its last copy.

| | |
| --- | --- |
| Connecting | `connect`, `listen_on`, `listening_port`, `accept`, `close_listener` |
| Talking | `send`, `receive`, `finish_sending`, `set_timeout`, `close_connection` |
| A given amount | `receive_exactly`, `receive_all` |

```coq
Definition ask (host : string) (port : int) (request : string) : itree networkE (option string) :=
  connected <- connect host port ;;
  match connected with
  | None => Ret None
  | Some c =>
    send c request ;;
    finish_sending c ;;
    receive_all c 1000000
  end.
```

What is sent at once may be received in parts, so `receive` answers with some
of what is to come. Operations that fail answer `None` or `false`. Nothing is
encrypted, and there is no UDP.

`Model/Net.v` and `Model/NetSpec.v` (not extracted) are the model and its rules. In a
`world`, the other side of a connection is a function from what it has heard to
what it says, or another socket of the same program. What a program cannot
know (how the bytes are divided, whether a timeout strikes) is the world's
`luck`, so a theorem about every world holds for every division. A program
that would wait forever satisfies no `spec`. The model leaves out that a `send`
waits when the other side does not receive. `tests/regression/net_model` proves
that `ask` gets its request back from an echoing server, and checks the model
against real sockets.

### `Effect/Random.v`, with `Mapping/Std/Random.v` and `Mapping/BDE/Random.v`

Random numbers (`randomE`), from two sources. A `generator` (a shared
`std::mt19937_64`) gives numbers that follow from its seed, the same on every
machine: for simulations, tests and games. The system (`std::random_device`)
gives numbers nobody can foretell: for passwords, keys and tokens.

| | |
| --- | --- |
| Generators | `new_generator`, `system_generator` (seeded by the system) |
| Numbers | `random_int`, `random_below`, `random_between`, `random_bool`, `random_chance`, `random_float` |
| Arrays | `choose`, `shuffle` |
| From the system | `system_int`, `system_below`, `system_bytes` |

```coq
Definition roll (g : generator) : itree randomE int :=
  a <- random_between g 1 6 ;;
  b <- random_between g 1 6 ;;
  Ret (PrimInt63.add a b).
```

Ranges and shuffles are written in Rocq rather than mapped to the
distributions of `<random>`, which each C++ library writes its own way.

`Model/Random.v` and `Model/RandomSpec.v` (not extracted) are the model and its rules.
Which numbers are drawn is up to the `world`, so a theorem holds whatever they
are: a number is in its range, a shuffled array has the same elements.
`equally_many` proves that a range is uniform, each number in it being made
from as many of those drawn. `mt19937_64` is the engine itself, for running a
program inside Rocq; `tests/regression/random_model` compares it with the C++.

### `Monad/ST.v`

A Haskell-style `ST` monad for mutable state, distinct from STM: the one
library of references and arrays, run locally (`ST.run`) or as the store of a
whole program (`ST.run_global`).
`STFacts.v`, `Model/STSpec.v` and `STArrayFacts.v` hold the
reasoning principles (not extracted). Require it qualified,
`From Crane Require Monad.ST.`, and write `ST.new_ref`, `ST.ref A`: importing
it would shadow ITree's `interp`. Its mapping instances are global, so a
qualified Require is enough.

A program is written against an abstract `ST.Refs` (the type of references
and of arrays, nothing more) and `ST.run` takes it polymorphic in it,
`forall R : ST.Refs, itree (ST.stE R V +' E) A`: inside the program a
reference is of an abstract type, so it cannot be inspected, forged or
returned from the run; only the model, `ST.model_refs`, knows that a
reference is a location. `ST.run` interprets the program in that model;
extraction instantiates it at `ST.cpp_refs` and runs it with `ST.run_cpp`, the
identity, to a value. `ST.run_global` has the same type and, in the model, is
`ST.run`: the store events interpreted into a state threaded through the
program's other events `E` (IO, say), which stay. Its C++ counterpart,
`ST.run_global_cpp : itree (ST.stE ST.cpp_refs V +' E) A -> itree E A`, is
the identity too, keeping those effects. `ST.run_dependent` and
`ST.run_global_dependent` take value types that mention the `Refs` (an array
of references, say). Values of different types share the store
through codes, `V : nat -> Type`; a `Code V A` instance gives `A` its code
(`code_const` does where every value has one type), so no operation takes
one.

The array and reference types are typed mappings:

| Rocq | C++ | Views |
| --- | --- | --- |
| `ST.ref A` | `std::shared_ptr<A>` | `const A*` (read), `A*` (write), borrow-only |
| `ST.array A` | `std::shared_ptr<std::vector<A>>` (`std::shared_ptr<std::valarray<bool>>` for `bool`) | `std::span<const A>` (read), `std::span<A>` (write), borrow-only |

| Operation | C++ | Contract |
| --- | --- | --- |
| `ST.new_ref v` | `std::make_shared<A>(v)` | takes `v`, fresh identity |
| `ST.read_ref r` | `*r` | reads `r` |
| `ST.write_ref r a` | `*r = a` | writes `r`, takes `a` |
| `ST.new_array n def` | `std::make_shared<std::vector<A>>(n, def)` (`std::make_shared<std::valarray<bool>>(def, n)`) | takes `def`, fresh identity |
| `ST.empty_array` | `std::make_shared<std::vector<A>>()` | fresh identity |
| `ST.array_length arr` | `arr.size()` | reads `arr` |
| `ST.read_array arr i` | `arr[i]` | reads `arr` |
| `ST.write_array arr i v` | `arr[i] = v` | writes `arr`, takes `v` |
| `ST.swap_array arr i j` | `std::swap(arr[i], arr[j])` | writes `arr` |

The C++ creating an array is the array type's: `new_array` and `empty_array`
construct their result (`ConstructResult`), which `ST.array_constructions`
and `ST.bool_array_constructions` (`CanonicalConstructions`) spell for the
element type at the use. `ST.array_to_list` and `ST.array_of_list` are
ordinary definitions over these: `array_to_list` reads the elements from the
last down, consing each on, and `array_of_list` fills an array of the list's
length with its head and writes the rest; both extract to `while` loops
(`ST.read_below`, `ST.write_from`, loopified wherever they are used).
`array_of_list` is a function (`ST::array_of_list`), except where it is used
at an element type whose array has a mapping of its own (`bool`): a use of a
definition at type arguments that select a `TypeMapping` for particular
arguments of a mapped type in its result is unfolded, so that the container
it makes is the one the array's mapping holds there.

So a helper that reads and writes one array extracts as its own function
taking `std::span<A>` (or `const std::shared_ptr<...>&` where it keeps the
array) instead of being inlined into its caller. A reference used only
through its views where it is created is a local (`A x = v;`), and so is
such an array (`std::vector<A> arr(n, def);`, `std::vector<A> arr{};`), passed to a callee taking a
span as it is. An array of `bool`s is a `std::valarray<bool>`
(`ST.bool_array_mapping`, more specific than `ST.array_mapping`): a
`std::vector<bool>` packs its elements into bits, which no `std::span<bool>`
can view. Arrays and references that escape are reference counted; cycles
through them are not collected.

Recursive `ST` code is an ordinary `Fixpoint`; one that is not structural
recursion recurses on an accessibility proof, which is erased
(`tests/monadic/st_quicksort`).

### `Monad/Error.v`

`Err`, the error type of runtime errors raised through ITree's exception
events.

---

## Utilities

### `Utils/Strings.v`, with `Mapping/Std/Strings.v` and `Mapping/BDE/Strings.v`

Working with `PrimString.string`s. All are in the module `Str`, and are
written with its name.

| | |
| --- | --- |
| Comparing | `eqb`, `is_empty`, `starts_with`, `ends_with` |
| Searching | `find`, `contains`; from a position, `search`, `search_any`, `search_other` |
| Parts | `between`, `from`, `trim`, `trim_start`, `trim_end` |
| Splitting | `split`, `split_first`, `lines`, `words` |
| Building | `join`, `replace_all`, `append`, `push`, `lower`, `upper` |
| Byte by byte | `fold` |
| Numbers | `to_int`, `of_int` |

```coq
From Corelib Require Import PrimInt63 PrimString.
From Crane Require Import Mapping.Std Mapping.Std.Strings.

(* "width = 80" *)
Definition setting (line : string) : option (string * int) :=
  match Str.split_first "=" line with
  | Some (name, value) =>
    match Str.to_int (Str.trim value) with
    | Some n => Some (Str.trim name, n)
    | None => None
    end
  | None => None
  end.
```

A string is bytes, and a position in it an `int` counted from 0; `lower` and
`upper` change ASCII letters only. `to_int` answers `None` for anything but
digits, and for a number of 2^63 or more, instead of one that has wrapped.

Those that are one call of `std::string`'s (`find`, `find_first_of`,
`starts_with`, `substr`, `std::to_string`) are mapped to it, and the others are
programs written with them, extracted as functions of a `struct Str`. A string
that a loop builds is moved from step to step, not copied. `split` and `words`
are not tail-recursive in Rocq: `Set Crane Loopify.` makes loops of them, which
long strings need.

`StringsFacts.v` (not extracted) proves what they do: `join sep (split sep s) =
s`, that no part has a separator in it, what `trim`, `words`, `find` and
`split_first` answer with, and that `to_int` reads back what `of_int` wrote.
`tests/regression/strings` compares the C++ with what Rocq computes.

## External types

### `External/Vector.v`, with `Mapping/Std/Vector.v` and `Mapping/BDE/Vector.v`

`vector A` as `std::vector<A>` (or `bsl::vector`): `empty_vector`, `get`,
`push`, `pop`, `size`, `is_empty`, `assign`. Shared definitions in
`External/Vector.v`.

### `External/StringView.v`, with `Mapping/Std/StringView.v` and `Mapping/BDE/StringView.v`

An axiomatized `string_view` type (`std::basic_string_view<char>`) with
`empty`, `empty_sv`, `sv_eq`, `length`, `substr`, `sv_get` (bounds-checked,
returns the byte as `0..255`, `0` out of range), `sv_at` (throws out of
range), `sv_of_string`, `contains`, and axioms relating them
(`External/StringView.v`). For strings used as values, prefer `Mapping.Std`,
whose `PrimString.string` mapping already passes read-only strings as
`std::string_view`.

---

## C++ runtime headers

Generated code includes these by name, so `theories/cpp` (or
`theories/cpp_bde` for BDE builds) must be on the include path
(`-I<crane>/theories/cpp`). They are header-only.

| Header | Contents |
| --- | --- |
| `small_vector.h` | `crane::small_vector<T, N>`, a stack with inline storage for the worklists of iterative destructors and the frame stacks of loopified functions |
| `fn.h`, `crane_fn.h` | `crane::fn<R(A...)>`, a closure as a shared immutable value; storing a callable into an erased field; ITree's `rec` and `call` in erased mode |
| `obj.h` | `crane::obj`, an erased value, shared rather than copied; `crane::writable(v).ref()`, a temporary an in-place argument binds; `crane::unreachable()` for builds before C++23; `crane::template_argument_t<T, I>`, used by view conversions |
| `shared_block.h` | the header of every shared runtime block: count and destroy function; immortal and sticky counts |
| `shared_variant.h`, `word.h` | `crane::shared_variant` (`Set Crane SharedVariant`) |
| `crane_variant.h` | `crane::variant` (`Set Crane FastVariant`) |
| `field.h` | `crane::field<T>` (`Set Crane BoxedFields`) |
| `saturating.h` | `crane::saturating_add`, `_sub`, `_mul`, `_cast`: the saturation arithmetic of `<numeric>` under whichever name the library declares (the C++26 draft's `std::add_sat` or the final `std::saturating_add`) |
| `rc.h` | `crane::rc<T>`, single-allocation non-atomic counting (`Set Crane NonAtomicRc`) |
| `pool.h` | the per-thread (or, under `SingleThreaded`, global) heap of small blocks |
| `lazy.h` | `crane::lazy<T>`, a memoising thunk for coinductive values |
| `arena.h` | scoped arenas (`Set Crane Arena`) |
| `persistent_array.h` | the copy-on-write array `PrimArray` maps to |
| `shared_array.h` | `crane::shared_array<T>`, an immutable shared array; static blocks for baked constants |
| `crane_int63.h` | the `PrimInt63` primitives without an operator (carrying products and two-word divisions loop) |
| `conslist.h` | `crane::list<T>`, a persistent cons list, available as a container mapping |
| `aggregate.h` | a struct's fields as a pack (C++26) or counted bindings (C++20) |
| `crane_bake.h` | the `Crane Bake` writer and reader |
| `crane_itree.h` | reified interaction trees |
| `crane_args.h` | `crane::arguments`, the command line that `main` records (`Monad/Args.v`) |
| `crane_list.h` | `crane::push_front`, building a program's list from a mapping's C++, whatever type lists are mapped to |
| `crane_real.h` | the `Real` class |
| `stm_adapter.h`, `crane-stm/` | the STM API and its implementation |
| `stats.h`, `count_rc.h` | measurement: event counters (`CRANE_STATS`), reference-count traffic (`CRANE_COUNT_RC=1` at extraction) |
