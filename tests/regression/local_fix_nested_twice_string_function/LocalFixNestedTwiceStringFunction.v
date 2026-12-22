(** [twice] of a local fixpoint returning [string -> string], whose branch
    is [twice] of a [let]-bound local fixpoint applied to two of its four
    arguments, a function transformer.  The [let] in argument position is
    written against the parameter's slot at its declared arity, as its body
    would be, so the partial application's closure takes its two remaining
    arguments curried, as [twice] calls it.
    Found by cranefuzz (round 50, FZ_PARR mode, seed 50005).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Corelib Require Import PrimString.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.


Module LocalFixNestedTwiceStringFunction.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

Definition s : PrimString.string :=
  twice
    (let fix go (l : list nat) (acc : PrimString.string -> PrimString.string) {struct l} : PrimString.string -> PrimString.string :=
       match l with
       | [] => fun _ => ""%pstring
       | _ :: _ =>
         twice
           (let fix go2 (l : list nat) (acc2 : (PrimString.string -> PrimString.string) -> PrimString.string -> PrimString.string) {struct l}
                : (PrimString.string -> PrimString.string) -> PrimString.string -> PrimString.string :=
              match l with
              | [] => acc2
              | _ :: _ => fun f x => PrimString.cat (f x) "a"%pstring
              end in go2 [1; 2] (fun _ _ => "q"%pstring))
           (fun x => x)
       end in go [4] (fun _ => "z"%pstring))
    ""%pstring.

Definition t : nat := match PrimString.compare s "aaaa"%pstring with Eq => 1 | _ => 0 end.
End LocalFixNestedTwiceStringFunction.

Crane Extraction "local_fix_nested_twice_string_function" LocalFixNestedTwiceStringFunction.
