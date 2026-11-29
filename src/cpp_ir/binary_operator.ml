(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The binary operators an expression applies ({!Grammar.Binary_operator}). *)

include Grammar.Binary_operator

(** The C++ source spelling of [op]. *)
let spelling : t -> string = function
  | Equal -> "=="
  | Not_equal -> "!="
  | And -> "&&"
  | Or -> "||"
  | Assign -> "="
  | Add -> "+"
  | Subtract -> "-"
  | Multiply -> "*"
  | Divide -> "/"
  | Modulo -> "%"
  | Less -> "<"
  | Less_equal -> "<="
  | Greater -> ">"
  | Greater_equal -> ">="
  | Bit_and -> "&"
  | Bit_or -> "|"
  | Bit_xor -> "^"
  | Shift_left -> "<<"
  | Shift_right -> ">>"

(** How tightly [op] binds, as C++'s grammar says: higher binds tighter. *)
let precedence : t -> int = function
  | Multiply | Divide | Modulo -> 13
  | Add | Subtract -> 12
  | Shift_left | Shift_right -> 11
  | Less | Less_equal | Greater | Greater_equal -> 9
  | Equal | Not_equal -> 8
  | Bit_and -> 7
  | Bit_xor -> 6
  | Bit_or -> 5
  | And -> 4
  | Or -> 3
  | Assign -> 2
