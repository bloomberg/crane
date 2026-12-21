(** Crane bug: a constant whose initialiser is a local fixpoint with a
    [PrimString.string] accumulator that it only reads ([PrimString.sub]).
    The lambda takes the accumulator as a [std::string_view], and the
    call passes [std::string_view("ab")], but the local is declared
    [crane::fn<std::string(List<uint64_t>, std::string)>]: "no matching
    function for call to object of type 'crane::fn<std::string
    (List<uint64_t>, std::string)>'".  The same
    fixpoint in a function body ([k2]) failed alike.
    Found by cranefuzz (round 49, FZ_SEP FZ_SANITIZE mode, seed 49006;
    not specific to separate extraction).
    Expected: compiles; [k1] and [k2 n] are the empty string,
    [t = 0]. *)
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimString PrimInt63.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ConstantLocalFixStringViewArgument.
Definition k1 : PrimString.string :=
  let fix go (l : list nat) (acc : PrimString.string) {struct l} : PrimString.string :=
    match l with
    | [] => PrimString.sub acc 0%uint63 0%uint63
    | _ :: _ => ""%pstring
    end
  in go [] "ab"%pstring.

Definition k2 (n : nat) : PrimString.string :=
  let fix go (l : list nat) (acc : PrimString.string) {struct l} : PrimString.string :=
    match l with
    | [] => PrimString.sub acc 0%uint63 0%uint63
    | _ :: _ => ""%pstring
    end
  in go [n] "ab"%pstring.

Definition t : nat := 0.
End ConstantLocalFixStringViewArgument.

Crane Extraction "constant_local_fix_string_view_argument" ConstantLocalFixStringViewArgument.
