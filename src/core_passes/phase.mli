(** Crane's functional Core IR: an extracted program, at a named phase.
    Extraction hands a program to {!extracted}; freezing takes it to the
    [frozen] program that normalization ({!Core_plan.Normal_form}) reads.

    Each phase names the grammar phase its program holds ({!Core.Phase}):
    an [extracted] program is a {!Core.Program.extracted}, whose types may
    hold metavariables, and a [frozen] one a {!Core.Program.t}, whose types
    cannot.  Which passes ran before freezing is the driver's schedule: a
    normal extraction runs the Core passes over the structure before it
    makes it a program, and proof display freezes the term as extracted.
    Selecting whole top-level modules keeps the phase; nothing else builds a
    program.

    {!freeze} is the conversion between the two grammar phases: each solved
    metavariable is replaced by its solution and each unsolved one by an
    immutable open annotation ({!Core.Type.Open}), read as erased, in the
    program and in the types its globals are registered at
    ({!Base.Table.freeze_types}).  That no metavariable survives it is the type's
    guarantee, not a check.  A local definition's open types are minted
    before it ({!Local_types}), and a slot filling a hole hands the answer to
    the terms that mention the hole.  [CRANE_CHECK_IR] checks the program's
    structural invariants, as it checks that rendering leaves the program it
    was planned against unchanged. *)

(** {2 Phases} Phantom indices for {!program}, in pipeline order. *)

(** As extraction produced it. *)
type extracted = Core.Phase.extracted * [`Extracted]

(** Checked, with no metavariable left ({!freeze}). *)
type frozen = Core.Phase.frozen * [`Frozen]

(** A program at the phase ['phase]: a pair of the grammar phase it holds
    and a tag naming the phase. *)
type 'phase program

(** The types the globals of a frozen program are registered at, frozen
    with it by the one freezer that froze its annotations. *)
type type_index = Core.Type.t Core.Ref.Can.Map.t

(** A program being normalized ({!Core_plan.Normal_form}): its structure,
    and what splicing decided about the partners of its loopified functions
    so far ({!Splices}). *)
type normalizing = {
  structure : Core.Program.t;
  splices : Splices.t;
  types : type_index;  (** the frozen program's ({!types}) *)
  opens : Base.Core_util.Supply.t;
      (** the supply the open annotations normalization mints are drawn
          from ({!open_supply}) *)
}

(** The immediate result of extraction. *)
val extracted : Core.Program.extracted -> extracted program

(** [freeze p] is [p], checked: no reference is declared twice, every
    polymorphic use is instantiated at its callee's own scheme with no
    metavariable in its instantiation, and no two terms -- reads, lets,
    local fixpoints, global uses -- are one {!Core.Occurrence.t}, which
    every consumer reads as one place in one definition.  Its annotations
    hold no metavariable either: each is replaced by its solution, or by an
    open annotation where extraction left it unsolved, and from here until
    the extraction ends none is made or solved.  Under
    [CRANE_TRACE_PIPELINE] it reports how many open annotations the program
    holds. *)
val freeze : extracted program -> frozen program

(** [check_normal_form ~replay p] checks that [p], the result of a
    normalization schedule, is in normal form: no two of its terms are one
    occurrence, as {!freeze} checks, and [p] is a fixed point of [replay] --
    normalizing it again keeps its top-level elements, in order, rewrites
    none of them and decides no partner otherwise.  A replay that changes
    the elements is reported as such before any element is compared.  The
    replay leaves the metavariable supply as it found it.  An anomaly names
    the broken invariant. *)
val check_normal_form : replay:(normalizing -> normalizing) -> normalizing -> unit

(** The frozen types of the frozen program's globals: the index froze with
    the program ({!freeze}), so the two cross into the backend together. *)
val types : frozen program -> type_index

(** The supply the open annotations minted after the program was frozen
    are drawn from: the one its extraction ended with, which numbered its
    metavariables. *)
val open_supply : frozen program -> Base.Core_util.Supply.t

(** [p], as normalization starts it: nothing spliced yet, with its types
    and its supply. *)
val normalizing : frozen program -> normalizing

(** The structure, at the grammar phase the program's phase holds. *)
val structure : ('g * _) program -> 'g Core.Program.at

(** [partition keep p] splits [p]'s top-level modules by [keep]. *)
val partition : (Names.ModPath.t -> bool) -> ('g * 't) program -> ('g * 't) program * ('g * 't) program

(** [partition_items keep p] splits each of [p]'s top-level modules by
    [keep] on its top-level items, a module left with none in neither
    program, the order of the modules kept in each. *)
val partition_items :
  (Names.ModPath.t -> 'g Core.Module.Structure_item.at -> bool) -> ('g * 't) program -> ('g * 't) program * ('g * 't) program

(** Each top-level module of [p], as a program of its own. *)
val modules : ('g * 't) program -> (Names.ModPath.t * ('g * 't) program) list

(** The open annotations reachable from [p]'s annotations
    ({!Core.Type.Open}), each counted once. *)
val open_annotations : frozen program -> int
