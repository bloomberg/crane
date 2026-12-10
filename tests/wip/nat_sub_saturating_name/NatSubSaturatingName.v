(** Crane bug: a [nat] subtraction is extracted as [std::sub_sat], the
    saturation-arithmetic name of the C++26 working draft.  The final C++26
    text renamed it [std::saturating_sub] ([__cpp_lib_saturation_arithmetic]
    202603L), and libc++ 23 (Homebrew LLVM 23.1) declares only the new name,
    so the extracted code does not compile there: "no member named 'sub_sat'
    in namespace 'std'".  It compiles with clang 22, which CI uses.
    Expected: [monus 7 3 = 4], [monus 3 7 = 0], with either library. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.

Module NatSubSaturatingName.
Definition monus (a b : nat) : nat := a - b.
End NatSubSaturatingName.

Crane Extraction "nat_sub_saturating_name" NatSubSaturatingName.
