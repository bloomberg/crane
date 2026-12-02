(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

type reference =
  | Parameter of string
  | Entity of string
  | Code

(** {2 Safety} *)

let normalize_line_endings text =
  let len = String.length text in
  let buf = Buffer.create len in
  let i = ref 0 in
  while !i < len do
    ( match text.[!i] with
    | '\r' ->
      Buffer.add_char buf '\n';
      if !i + 1 < len && text.[!i + 1] = '\n' then incr i
    | c -> Buffer.add_char buf c );
    incr i
  done;
  Buffer.contents buf

let safe_line line =
  let n = String.length line in
  if n > 0 && line.[n - 1] = '\\' then line ^ "_" else line

(** {2 Inline markup} *)

let escape text =
  let buf = Buffer.create (String.length text) in
  String.iter
    (fun c ->
      match c with
      | '\\' | '@' | '<' | '>' | '&' | '#' | '%' | '`' ->
        Buffer.add_char buf '\\';
        Buffer.add_char buf c
      | c -> Buffer.add_char buf c )
    text;
  Buffer.contents buf

let is_word_char c =
  match c with
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
  | c -> Char.code c >= 128

let is_blank c = c = ' ' || c = '\t' || c = '\n'

(** Runs of blanks, newlines included, as one space: a reference or a code
    span may be broken across lines of the source, not of the output. *)
let squash s =
  String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (fun c -> if is_blank c then ' ' else c) s)))

(** [s] as code.  A Markdown code span, delimited by more backticks than
    it holds in a row and padded where it starts or ends with one or ends
    with a backslash, which would escape the closing backtick; but where it
    holds a [.], [?] or [!] before a blank, which Doxygen's autobrief may
    take for the end of the first sentence even inside a span, [<tt>] with
    those escaped, as the text around it is.  Nothing is no code: it is
    written as the brackets it came from. *)
let code_span s =
  let ends_sentence i = (s.[i] = '.' || s.[i] = '?' || s.[i] = '!') && i + 1 < String.length s && is_blank s.[i + 1] in
  if s = "" then "[]"
  else if List.exists ends_sentence (List.init (String.length s) Fun.id) then
    let buf = Buffer.create (String.length s + 16) in
    String.iter
      (fun c ->
        match c with
        | '.' | '?' | '!' -> Buffer.add_char buf '\\'; Buffer.add_char buf c
        | c -> Buffer.add_string buf (escape (String.make 1 c)) )
      s;
    "<tt>" ^ Buffer.contents buf ^ "</tt>"
  else
    let longest = ref 0 and run = ref 0 in
    String.iter (fun c -> if c = '`' then (incr run; longest := max !longest !run) else run := 0) s;
    let fence = String.make (!longest + 1) '`' in
    let last = s.[String.length s - 1] in
    let pad = if s.[0] = '`' || last = '`' || last = '\\' then " " else "" in
    fence ^ pad ^ s ^ pad ^ fence

(** [closing s i]: [s.[i]] a ['['], the index of the matching [']']. *)
let closing s i =
  let len = String.length s in
  let rec go j depth =
    if j >= len then None
    else
      match s.[j] with
      | '[' -> go (j + 1) (depth + 1)
      | ']' -> if depth = 1 then Some j else go (j + 1) (depth - 1)
      | _ -> go (j + 1) depth
  in
  go (i + 1) 1

(** [same_line s i c] is the index of the next [c] after [i] before the end
    of the line. *)
let same_line s i c =
  let len = String.length s in
  let rec go j = if j >= len || s.[j] = '\n' then None else if s.[j] = c then Some j else go (j + 1) in
  go (i + 1)

(** The end of an emphasis opened at [i]: a [_] after a non-blank, before
    the end of the word, on the same line. *)
let emphasis_end s i =
  let len = String.length s in
  let opens = i + 1 < len && not (is_blank s.[i + 1]) && (i = 0 || not (is_word_char s.[i - 1])) in
  let rec go j =
    match same_line s j '_' with
    | Some k when (not (is_blank s.[k - 1])) && (k + 1 >= len || not (is_word_char s.[k + 1])) -> Some k
    | Some k -> go k
    | None -> None
  in
  if opens then go i else None

let rec inline ~resolve s =
  let len = String.length s in
  let buf = Buffer.create (len + 16) in
  let rec go i =
    if i < len then
      match s.[i] with
      | '[' -> (
        match closing s i with
        | Some j ->
          let inner = String.sub s (i + 1) (j - i - 1) in
          let written =
            if String.length inner >= 2 && inner.[0] = '[' && inner.[String.length inner - 1] = ']' then
              code_span (squash (String.sub inner 1 (String.length inner - 2)))
            else
              match resolve (squash inner) with
              | Parameter p -> "@p " ^ p
              | Entity e -> code_span e
              | Code -> code_span (squash inner)
          in
          Buffer.add_string buf written;
          go (j + 1)
        | None ->
          Buffer.add_char buf '[';
          go (i + 1) )
      | '#' -> (
        match same_line s i '#' with
        | Some j when j > i + 1 ->
          Buffer.add_string buf (String.sub s (i + 1) (j - i - 1));
          go (j + 1)
        | _ ->
          Buffer.add_string buf "\\#";
          go (i + 1) )
      | '%' -> (
        match same_line s i '%' with
        | Some j when j > i + 1 -> go (j + 1)
        | _ ->
          Buffer.add_string buf "\\%";
          go (i + 1) )
      | '_' -> (
        match emphasis_end s i with
        | Some j ->
          Buffer.add_string buf ("*" ^ inline ~resolve (String.sub s (i + 1) (j - i - 1)) ^ "*");
          go (j + 1)
        | None ->
          Buffer.add_char buf '_';
          go (i + 1) )
      | '<' when i + 1 < len && s.[i + 1] = '<' -> (
        let rec close j =
          if j + 1 >= len then None else if s.[j] = '>' && s.[j + 1] = '>' then Some j else close (j + 1)
        in
        match close (i + 2) with
        | Some j ->
          Buffer.add_string buf (code_span (squash (String.sub s (i + 2) (j - i - 2))));
          go (j + 2)
        | None ->
          Buffer.add_string buf "\\<\\<";
          go (i + 2) )
      | c ->
        Buffer.add_string buf (escape (String.make 1 c));
        go (i + 1)
  in
  go 0;
  Buffer.contents buf

(** {2 Blocks} *)

let leading_blanks l =
  let n = String.length l in
  let rec go i = if i < n && (l.[i] = ' ' || l.[i] = '\t') then go (i + 1) else i in
  go 0

let drop n l = String.sub l (min n (String.length l)) (max 0 (String.length l - n))

(** The lines of a code block without the indentation they share. *)
let dedent lines =
  let indents = List.filter_map (fun l -> if String.trim l = "" then None else Some (leading_blanks l)) lines in
  let common = List.fold_left min max_int indents in
  List.map (fun l -> if String.trim l = "" then "" else drop common l) lines

(** A heading line of a module's documentation: its level (the stars it
    opens with) and its text. *)
let heading l =
  let n = String.length l in
  let rec stars i = if i < n && l.[i] = '*' then stars (i + 1) else i in
  let k = stars 0 in
  if k > 0 && k < n && l.[k] = ' ' then Some (k, String.trim (drop k l)) else None

(** A block of the comment. *)
type block =
  | Prose of string list
  | Code_block of string list
  | Heading of int * string
  | Blank

(** [code_delimiters] are the opening and closing lines of a code block. *)
let code_delimiters = [("[[", "]]"); ("<<", ">>")]

let blocks ~headings lines =
  let rec go acc prose = function
    | [] -> List.rev (flush acc prose)
    | l :: rest -> (
      let t = String.trim l in
      match List.assoc_opt t code_delimiters with
      | Some close ->
        let rec body code = function
          | [] -> (List.rev code, [])
          | l :: rest when String.equal (String.trim l) close -> (List.rev code, rest)
          | l :: rest -> body (l :: code) rest
        in
        let code, rest = body [] rest in
        go (Code_block (dedent code) :: flush acc prose) [] rest
      | None when t = "" -> go (Blank :: flush acc prose) [] rest
      | None -> (
        match if headings && prose = [] then heading t else None with
        | Some (level, text) -> go (Heading (level, text) :: flush acc prose) [] rest
        | None -> go acc (t :: prose) rest ) )
  and flush acc = function [] -> acc | prose -> Prose (List.rev prose) :: acc in
  go [] [] lines

(** Whether the prose line [l] opens a list item, which starts a line of
    its own. *)
let opens_item l =
  let n = String.length l in
  let rec digits i = if i < n && l.[i] >= '0' && l.[i] <= '9' then digits (i + 1) else i in
  let k = digits 0 in
  (n >= 2 && (l.[0] = '-' || l.[0] = '*' || l.[0] = '+') && l.[1] = ' ')
  || (k > 0 && k + 1 < n && (l.[k] = '.' || l.[k] = ')') && l.[k + 1] = ' ')

(** The lines of a paragraph as one line each up to the next list item: the
    source's breaks are not the output's, which the layout chooses
    ({!Emit.Layout}). *)
let rejoin lines =
  List.rev
    (List.fold_left
       (fun acc l -> match acc with prev :: rest when not (opens_item l) -> (prev ^ " " ^ l) :: rest | _ -> l :: acc)
       [] lines)

(** [lines] with a full stop ending the paragraph's last sentence, where it
    lacks one and the line is not a list item. *)
let full_stop lines =
  match List.rev lines with
  | last :: rest when not (opens_item last) ->
    let n = String.length last in
    let ends_word =
      n > 0 && match last.[n - 1] with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '`' | ')' | '*' | '\'' | '"' -> true | _ -> false
    in
    List.rev ((if ends_word then last ^ "." else last) :: rest)
  | _ -> lines

let render ~stop ~resolve = function
  | Prose lines -> (if stop then full_stop else Fun.id) (rejoin (String.split_on_char '\n' (inline ~resolve (String.concat "\n" lines))))
  | Code_block code -> ("@code" :: code) @ ["@endcode"]
  | Heading (level, text) -> [String.make (level + 1) '#' ^ " " ^ inline ~resolve text]
  | Blank -> [""]

(** [lines] without blank lines at either end or two in a row. *)
let tidy lines =
  let rec squeeze = function
    | "" :: ("" :: _ as rest) -> squeeze rest
    | l :: rest -> l :: squeeze rest
    | [] -> []
  in
  let rec strip = function "" :: rest -> strip rest | l -> l in
  List.rev (strip (List.rev (strip (squeeze lines))))

let translate ?(headings = false) ?(full_stops = false) ~resolve text =
  let lines = String.split_on_char '\n' (normalize_line_endings text) in
  tidy (List.concat_map (render ~stop:full_stops ~resolve) (blocks ~headings lines)) |> List.map safe_line

(** {2 Comment lines} *)

let tag = "crane.doc"

let comment ?(indent = "") = function
  | [] -> Pp.mt ()
  | lines ->
    Pp.tag tag
      Pp.(prlist (fun l -> str (indent ^ if l = "" then "///" else "/// " ^ safe_line l) ++ fnl ()) lines)

let trailing = function
  | [] -> Pp.mt ()
  | lines ->
    Pp.tag tag Pp.(prlist_with_sep fnl (fun l -> str (if l = "" then " ///<" else " ///< " ^ safe_line l)) lines)
