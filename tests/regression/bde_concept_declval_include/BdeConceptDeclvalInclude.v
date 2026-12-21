(** Found by Ephyra (round 23, BDE flavour; there inside a [Crane Bake]
    unit). A module type with a function parameter [op : t -> t -> t]
    becomes a concept whose requires-clause calls [M::op] on [declval]s.

    Expected: compiles, [result = 8].

    Fixed: "no template named 'declval' in namespace 'bsl'".  The concept
    wrote [bsl::declval], declared in <bsl_utility.h>, which nothing
    included, and the concept's include demands did not name the header
    [declval] is declared in.  A concept now demands <utility> for its
    [declval]s, which BDE writes [std::declval], as it writes
    [std::forward]. *)
From Crane Require Import Mapping.BDE.NatInt Mapping.BDE.
From Crane Require Import Extraction.

Module BdeConceptDeclvalInclude.

Module Type SIG.
  Parameter t : Type.
  Parameter op : t -> t -> t.
End SIG.

Module N <: SIG.
  Definition t := nat.
  Definition op := Nat.add.
End N.

Module F (E : SIG).
  Definition twice (x : E.t) : E.t := E.op x x.
End F.

Module FN := F N.

Definition result : nat := FN.twice 4.

End BdeConceptDeclvalInclude.

Crane Extraction "bde_concept_declval_include" BdeConceptDeclvalInclude.
