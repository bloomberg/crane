(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

let separate_underscores s =
  let b = Buffer.create (String.length s) in
  String.iteri
    (fun i c ->
      Buffer.add_char b
        (if c = '_' && i > 0 && Buffer.nth b (Buffer.length b - 1) = '_'
         then 'p' else c) )
    s;
  Buffer.contents b

let role r =
  assert (r <> "" && Char.uppercase_ascii r.[0] = r.[0] && r.[0] <> '_');
  "Crane" ^ r

let id r = Id.of_string (role r)

let indexed r i = Id.of_string (role r ^ string_of_int i)

let member r ~of_ i = if of_ = 1 then id r else indexed r i

let companion x r =
  Id.of_string (separate_underscores (Id.to_string x ^ "_crane_" ^ r))

let is_companion r y = String.ends_with ~suffix:("_crane_" ^ r) (Id.to_string y)

let joined a b =
  if String.ends_with ~suffix:"_" a && String.starts_with ~prefix:"_" b
  then a ^ String.sub b 1 (String.length b - 1)
  else if String.ends_with ~suffix:"_" a || String.starts_with ~prefix:"_" b then a ^ b
  else a ^ "_" ^ b

let suffixed x s =
  let x = Id.to_string x in
  let n = String.length x in
  let rec stem i = if i > 0 && x.[i - 1] = '_' then stem (i - 1) else i in
  let i = stem n in
  if i = 0 then Id.of_string (x ^ s)
  else Id.of_string (String.sub x 0 i ^ "_" ^ s ^ String.sub x i (n - i))

let prefixed p x =
  let s = Id.to_string x in
  Id.of_string (if s <> "" && s.[0] = '_' then p ^ s else p ^ "_" ^ s)

let cursor = function
  | None -> Id.of_string "cur"
  | Some x -> prefixed "cur" x

let plain s =
  s <> ""
  && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) s
  && s.[0] <> '_'
  && not (s.[0] >= '0' && s.[0] <= '9')
  && separate_underscores s = s

let role_of x =
  let s = Id.to_string x in
  let n = String.length s in
  if n > 5 && String.sub s 0 5 = "Crane" && Char.uppercase_ascii s.[5] = s.[5] && s.[5] <> '_' then
    Some (String.sub s 5 (n - 5))
  else None
