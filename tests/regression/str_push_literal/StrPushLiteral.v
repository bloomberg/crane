(** [Str.push] ([Utils.Strings]) of a string literal makes the literal the
    [std::string] the character is appended to,
      (std::string("a") + static_cast<char>(INT64_C(66))).substr(0, 16777211)
    rather than adding the character to the literal's address; and a
    conditional between two literals is pushed onto as a string.
    Found by hand while extending cranefuzz to [Utils.Strings] (round 50).
    Expected: compiles; [t_lit = 1], [t_if = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Mapping.Std.Strings.
From Corelib Require Import PrimString.
From Stdlib Require Import Uint63.
From Crane Require Extraction.


Module StrPushLiteral.
Definition t_lit : nat :=
  if Str.eqb (Str.push "a"%pstring 66%uint63) "aB"%pstring then 1 else 0.

Definition f (b : bool) : PrimString.string :=
  Str.push (if b then "a"%pstring else "b"%pstring) 66%uint63.
Definition t_if : nat := if Str.eqb (f false) "bB"%pstring then 1 else 0.
End StrPushLiteral.

Crane Extraction "str_push_literal" StrPushLiteral.
