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
      | '\\' | '@' | '<' | '>' | '&' | '#' | '%' ->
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

(** [s] as a Markdown code span: delimited by more backticks than it holds
    in a row, padded where it starts or ends with one, or ends with a
    backslash, which would escape the closing backtick.  Nothing is no
    span: it is written as the brackets it came from. *)
let code_span s =
  if s = "" then "[]"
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
              | Entity e -> e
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

let render ~resolve = function
  | Prose lines -> String.split_on_char '\n' (inline ~resolve (String.concat "\n" lines))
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

(** Whether Doxygen, taking the first sentence of [lines] as the brief
    ([JAVADOC_AUTOBRIEF]), would end it inside a code span: the sentence
    ends at the first [.], [?] or [!] of its paragraph followed by anything
    but a letter, a digit or an underscore, wherever it is. *)
let brief_ends_in_code lines =
  let rec paragraph = function "" :: _ | [] -> [] | l :: rest -> l :: paragraph rest in
  let text = String.concat "\n" (paragraph lines) in
  let n = String.length text in
  let continues i = i < n && is_word_char text.[i] in
  let rec go i fence =
    if i >= n then false
    else
      match text.[i] with
      | '`' ->
        let j = ref i in
        while !j < n && text.[!j] = '`' do incr j done;
        let run = !j - i in
        go !j (if fence = 0 then run else if fence = run then 0 else fence)
      | '.' | '?' | '!' when not (continues (i + 1)) -> fence > 0
      | _ -> go (i + 1) fence
  in
  go 0 0

let translate ?(headings = false) ~resolve text =
  let lines = String.split_on_char '\n' (normalize_line_endings text) in
  let lines = tidy (List.concat_map (render ~resolve) (blocks ~headings lines)) in
  (* A brief Doxygen would cut inside a span is stated as the first
     paragraph instead. *)
  let lines =
    match lines with
    | first :: rest when brief_ends_in_code (first :: rest) -> ("@brief " ^ first) :: rest
    | lines -> lines
  in
  List.map safe_line lines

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
