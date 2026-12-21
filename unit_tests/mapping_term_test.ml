(* Folding an operation mapping's structured body (R1-R3) at the boundaries
   of its integer types, and the spelling of the literals it folds to. *)

open Crane_plugin
open Base.Mapping_term
module It = Cpp_ir.Integer_type

let check name cond =
  if not cond then (
    Printf.eprintf "mapping_term: %s\n" name;
    exit 1 )

exception Failed

let fail _ = raise Failed
let z = Z.of_string
let two_63 = z "9223372036854775808"
let max_u64 = z "18446744073709551615"

let fold ?(arg_type = fun _ -> None) ?arg_literal e = fold ~fail ~arg_type ?arg_literal e
let fails e = match fold e with _ -> false | exception Failed -> true
let lit t v = Lit (t, z v)
let conv k t e = Convert (k, Plan (Int t), e)

let () =
  (* R1, Wrap: modulo two to the width, into the target's range. *)
  check "-1 wraps to uint8 255" (fold (conv Wrap U8 (lit I32 "-1")) = lit U8 "255");
  check "255 wraps to uint8 255" (fold (conv Wrap U8 (lit I32 "255")) = lit U8 "255");
  check "256 wraps to uint8 0" (fold (conv Wrap U8 (lit I32 "256")) = lit U8 "0");
  check "255 wraps to int8 -1" (fold (conv Wrap I8 (lit I32 "255")) = lit I8 "-1");
  check "-1 wraps to size_t 2^64-1" (fold (conv Wrap Size (lit I64 "-1")) = Lit (Size, max_u64));
  check "2^63 wraps to int64 min" (fold (conv Wrap I64 (Lit (U64, two_63))) = Lit (I64, Z.neg two_63));
  check "2^64-1 wraps to int64 -1" (fold (conv Wrap I64 (Lit (U64, max_u64))) = lit I64 "-1");
  check "char wrap is the platform's" (fold (conv Wrap Char (lit I32 "200")) = conv Wrap Char (lit I32 "200"));
  (* R1, Exact: the value, which must fit. *)
  check "2^64-1 is exactly a uint64" (fold (conv Exact U64 (Lit (U64, max_u64))) = Lit (U64, max_u64));
  check "2^63 is not an int64" (fails (conv Exact I64 (Lit (U64, two_63))));
  check "-1 is not a size_t" (fails (conv Exact Size (lit I32 "-1")));
  check "256 is not a uint8" (fails (conv Exact U8 (lit I32 "256")));
  check "255 is a uint8" (fold (conv Exact U8 (lit I32 "255")) = lit U8 "255");
  (* R1, Saturate: clamped. *)
  check "-1 saturates to uint8 0" (fold (conv Saturate U8 (lit I32 "-1")) = lit U8 "0");
  check "256 saturates to uint8 255" (fold (conv Saturate U8 (lit I32 "256")) = lit U8 "255");
  check "2^64-1 saturates to int64 max" (fold (conv Saturate I64 (Lit (U64, max_u64))) = Lit (I64, Z.pred two_63));
  (* R1 on an argument a use supplies as a literal. *)
  let u64 _ = Some It.U64 in
  check "a literal argument folds"
    (fold ~arg_type:u64 ~arg_literal:(fun _ -> Some (z "5")) (conv Exact Size (Arg 0)) = lit Size "5");
  check "a literal argument out of its type's range does not"
    (fold ~arg_type:(fun _ -> Some It.U8) ~arg_literal:(fun _ -> Some (z "256")) (conv Wrap Size (Arg 0))
     = conv Wrap Size (Arg 0));
  (* R2: a conversion to the operand's own type. *)
  check "uint64 to uint64 goes" (fold ~arg_type:u64 (conv Exact U64 (Arg 0)) = Arg 0);
  check "uint64 to size_t stays" (fold ~arg_type:u64 (conv Exact Size (Arg 0)) = conv Exact Size (Arg 0));
  check "an unknown type stays" (fold (conv Exact U64 (Arg 0)) = conv Exact U64 (Arg 0));
  check "uint8 + uint8 is an int"
    (let u8 _ = Some It.U8 in
     fold ~arg_type:u8 (conv Exact I32 (Binop (Add, Arg 0, Arg 1))) = Binop (Add, Arg 0, Arg 1));
  (* R3: an Exact conversion to a type holding the operand's values. *)
  let i32 _ = Some It.I32 in
  check "through a wider Exact"
    (fold ~arg_type:i32 (conv Wrap U8 (conv Exact I64 (Arg 0))) = conv Wrap U8 (Arg 0));
  check "size_t holds every uint64"
    (fold ~arg_type:u64 (conv Wrap U8 (conv Exact Size (Arg 0))) = conv Wrap U8 (Arg 0));
  check "never through Wrap"
    (fold ~arg_type:i32 (conv Wrap U8 (conv Wrap I64 (Arg 0))) = conv Wrap U8 (conv Wrap I64 (Arg 0)));
  check "not through a narrower Exact"
    (let i64 _ = Some It.I64 in
     fold ~arg_type:i64 (conv Wrap U8 (conv Exact I32 (Arg 0))) = conv Wrap U8 (conv Exact I32 (Arg 0)));
  (* R4: operators on literals, with C++'s semantics for the operands'
     types. *)
  let max_i64 = Z.pred two_63 and min_i64 = Z.neg two_63 in
  check "uint64 wraps on +" (fold (Binop (Add, Lit (U64, max_u64), lit U64 "1")) = lit U64 "0");
  check "uint64 wraps on -" (fold (Binop (Subtract, lit U64 "0", lit U64 "1")) = Lit (U64, max_u64));
  check "int64 overflow is not folded"
    (fold (Binop (Add, Lit (I64, max_i64), lit I64 "1")) = Binop (Add, Lit (I64, max_i64), lit I64 "1"));
  check "int64 min / -1 is not folded"
    (fold (Binop (Divide, Lit (I64, min_i64), lit I64 "-1")) = Binop (Divide, Lit (I64, min_i64), lit I64 "-1"));
  check "int64 min % -1 is not folded"
    (fold (Binop (Modulo, Lit (I64, min_i64), lit I64 "-1")) = Binop (Modulo, Lit (I64, min_i64), lit I64 "-1"));
  check "a zero divisor is not folded" (fold (Binop (Divide, lit U64 "5", lit U64 "0")) = Binop (Divide, lit U64 "5", lit U64 "0"));
  check "division truncates toward zero" (fold (Binop (Divide, lit I32 "-7", lit I32 "2")) = lit I32 "-3");
  check "the remainder takes the dividend's sign" (fold (Binop (Modulo, lit I32 "-7", lit I32 "2")) = lit I32 "-1");
  check "int and uint64 meet at uint64" (fold (Binop (Add, lit I32 "-1", lit U64 "1")) = lit U64 "0");
  check "-1 < 1u is false" (fold (Binop (Less, lit I32 "-1", lit U32 "1")) = Bool_lit false);
  check "-1 < int64 1 is true" (fold (Binop (Less, lit I32 "-1", lit I64 "1")) = Bool_lit true);
  check "uint8 + uint8 is an int" (fold (Binop (Add, lit U8 "255", lit U8 "1")) = lit I32 "256");
  check "size_t meets only itself" (fold (Binop (Add, lit Size "1", lit U64 "1")) = Binop (Add, lit Size "1", lit U64 "1"));
  check "uint32 shifts out" (fold (Binop (Shift_left, lit U32 "4294967295", lit I32 "1")) = lit U32 "4294967294");
  check "a shift by the width is not folded"
    (fold (Binop (Shift_left, lit U64 "1", lit I32 "64")) = Binop (Shift_left, lit U64 "1", lit I32 "64"));
  check "a negative shift is not folded"
    (fold (Binop (Shift_right, lit U64 "1", lit I32 "-1")) = Binop (Shift_right, lit U64 "1", lit I32 "-1"));
  check "a signed right shift floors" (fold (Binop (Shift_right, lit I64 "-3", lit I32 "1")) = lit I64 "-2");
  check "a uint8 promotes before a shift" (fold (Binop (Shift_left, lit U8 "255", lit I32 "1")) = lit I32 "510");
  check "-uint64 1 wraps" (fold (Unop (Neg, lit U64 "1")) = Lit (U64, max_u64));
  check "-int64 min is not folded" (fold (Unop (Neg, Lit (I64, min_i64))) = Unop (Neg, Lit (I64, min_i64)));
  check "~uint32 0" (fold (Unop (Bit_not, lit U32 "0")) = lit U32 "4294967295");
  check "!0" (fold (Unop (Not, lit I32 "0")) = Bool_lit true);
  check "sub_sat clamps at 0" (fold (Saturating (Sub_sat, lit U64 "1", lit U64 "2")) = lit U64 "0");
  check "add_sat clamps at 2^64-1" (fold (Saturating (Add_sat, Lit (U64, max_u64), lit U64 "1")) = Lit (U64, max_u64));
  check "mul_sat clamps at int64 min" (fold (Saturating (Mul_sat, Lit (I64, min_i64), lit I64 "2")) = Lit (I64, min_i64));
  check "sub_sat of a variable stays"
    (fold ~arg_type:u64 (Saturating (Sub_sat, Arg 0, lit U64 "1")) = Saturating (Sub_sat, Arg 0, lit U64 "1"));
  check "sub_sat of literal arguments"
    (fold ~arg_type:u64 ~arg_literal:(fun i -> Some (z (if i = 0 then "3" else "5"))) (Saturating (Sub_sat, Arg 0, Arg 1)) = lit U64 "0");
  (* R5: a conditional on a literal. *)
  let div = Cond (Arg 1, Binop (Divide, Arg 0, Arg 1), lit I32 "0") in
  let nat_lit v i = if i = 1 then Some (z v) else None in
  check "x / 2 needs no zero test" (fold ~arg_type:u64 ~arg_literal:(nat_lit "2") div = Binop (Divide, Arg 0, Arg 1));
  check "x / 0 is 0 at the conditional's type, uint64"
    (fold ~arg_type:u64 ~arg_literal:(nat_lit "0") div = lit U64 "0");
  check "a variable condition stays" (fold ~arg_type:u64 div = div);
  check "branches of unknown types stay"
    (fold (Cond (lit I32 "1", Arg 0, Arg 1)) = Cond (lit I32 "1", Arg 0, Arg 1));
  check "the taken branch converted to the common type"
    (fold ~arg_type:(fun i -> if i = 0 then Some It.I32 else Some It.U64) (Cond (Bool_lit true, Arg 0, Arg 1))
     = Convert (Wrap, Plan (Int U64), Arg 0));
  check "a folded comparison decides" (fold (Cond (Binop (Less, lit U64 "1", lit U64 "2"), lit U64 "7", lit U64 "8")) = lit U64 "7");
  (* Literals, as C++ spells them. *)
  check "size_t literal" (It.spell_literal Size (z "5") = "5uz");
  check "uint64 max" (It.spell_literal U64 max_u64 = "UINT64_C(18446744073709551615)");
  check "int64 min" (It.spell_literal I64 (Z.neg two_63) = "INT64_MIN");
  check "int64 -1" (It.spell_literal I64 (z "-1") = "INT64_C(-1)");
  check "int -1" (It.spell_literal I32 (z "-1") = "-1");
  check "uint8 255" (It.spell_literal U8 (z "255") = "uint8_t{255}");
  check "uint32" (It.spell_literal U32 (z "1") = "1u");
  (* The text the legacy readers see. *)
  check "text"
    (text (Cond (Binop (Less, Arg 0, Arg 1), Convert (Exact, Plan (Int Size), Arg 0), lit I32 "0"))
     = "((%a0 < %a1) ? static_cast<std::size_t>(%a0) : 0)");
  check "a member of an argument" (text (Member (Arg 0, "first")) = "%a0.first")
;;

let () =
  (* Splice counts, read off the term. *)
  let body = Method (Binop (Add, Arg 0, Arg 1), "substr", [Arg 0; lit I32 "0"]) in
  check "splices twice" (splices body 0 = 2);
  check "splices once" (splices body 1 = 1);
  check "splices not" (splices body 2 = 0);
  (* A string literal's text uses C++'s octal escapes, not OCaml's decimal
     ones. *)
  check "string literal text" (text (String_lit "\xc3\xa9\"\\") = "\"\\303\\251\\\"\\\\\"");
  (* A statement body: its locals, where it may return, and how often it
     names an argument. *)
  let module C = Base.Mapping_descriptor.Cpp in
  let resolve ?(yields_unit = false) body =
    fold_statements ~fail
      ~arg_type:(fun _ -> None)
      (resolve_statements ~fail ~headers:[] ~constructs:None ~arg:int_of_string
         ~ty:(function C.Name s -> Plan (Name s) | _ -> Result)
         ~arg_type:(fun _ -> None) ~result_type:None ~yields_unit body)
  in
  let refused ?yields_unit body = match resolve ?yields_unit body with _ -> false | exception Failed -> true in
  let arg = C.Arg "0" and x = C.Var "x" in
  check "a local is named" (resolve [C.Bind ("x", arg); C.Return x] = [Bind ("x", Arg 0); Return (Local "x")]);
  check "an unbound local" (refused [C.Return x]);
  check "a local out of its block" (refused [C.Block [C.Bind ("x", arg)]; C.Return x]);
  check "a local declared twice" (refused [C.Bind ("x", arg); C.Block [C.Bind ("x", arg)]; C.Return x]);
  check "a local that is no identifier" (refused [C.Bind ("x y", arg); C.Return arg]);
  check "no result" (refused [C.Do arg]);
  check "no result needed" (resolve ~yields_unit:true [C.Do arg] = [Do (Arg 0)]);
  check "a path without its result" (refused [C.If (arg, [C.Return arg], [])]);
  check "a path that throws" (not (refused [C.If (arg, [C.Return arg], [C.Throw (C.Name "E", [])])]));
  check "a return before another statement" (refused [C.Return arg; C.Return arg]);
  check "a return in a loop" (refused [C.While (arg, [C.Return arg]); C.Return arg]);
  check "a return in unit's body" (refused ~yields_unit:true [C.If (arg, [C.Return arg], [])]);
  check "a branch that is decided"
    (resolve [C.If (C.Bool_lit true, [C.Bind ("x", arg)], [C.Do arg]); C.Return arg] = [Bind ("x", Arg 0); Return (Arg 0)]);
  let splices body = statement_splices (resolve body) 0 in
  check "an argument read first" (splices [C.Declare ("x", C.Name "T", []); C.Return arg] = 1);
  check "an argument read after a statement" (splices [C.Bind ("x", C.Bool_lit true); C.Return arg] = 2)
