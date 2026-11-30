(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

type comment = {
  start : int;
  stop : int;
  body : string;
}

(** {2 Source text} *)

(** [skip_string s i], [s.[i]] the opening quote, is the index after the
    closing one.  A doubled quote stands for one quote. *)
let skip_string s i =
  let len = String.length s in
  let rec go j =
    if j >= len then len
    else if s.[j] = '"' then if j + 1 < len && s.[j + 1] = '"' then go (j + 2) else j + 1
    else go (j + 1)
  in
  go (i + 1)

(** [skip_comment s i], [i] just after an opening [(*], is the index after
    the matching [*)]: nested comments and strings inside are skipped. *)
let skip_comment s i =
  let len = String.length s in
  let rec go j depth =
    if j >= len then len
    else
      match s.[j] with
      | '(' when j + 1 < len && s.[j + 1] = '*' -> go (j + 2) (depth + 1)
      | '*' when j + 1 < len && s.[j + 1] = ')' -> if depth = 1 then j + 2 else go (j + 2) (depth - 1)
      | '"' -> go (skip_string s j) depth
      | _ -> go (j + 1) depth
  in
  go i 1

let opens_comment s i = i + 1 < String.length s && s.[i] = '(' && s.[i + 1] = '*'

(** Whether the comment opening at [i] is a doc comment: two stars after
    the parenthesis, then neither a parenthesis nor a third star. *)
let opens_doc s i =
  opens_comment s i
  && i + 3 < String.length s
  && s.[i + 2] = '*'
  && s.[i + 3] <> ')'
  && s.[i + 3] <> '*'

let comments s =
  let len = String.length s in
  let rec go i acc =
    if i >= len then List.rev acc
    else if s.[i] = '"' then go (skip_string s i) acc
    else if opens_comment s i then
      let stop = skip_comment s (i + 2) in
      if opens_doc s i then
        let body_stop = if stop >= i + 5 && stop <= len then stop - 2 else len in
        go stop ({start = i; stop; body = String.sub s (i + 3) (max 0 (body_stop - i - 3))} :: acc)
      else go stop acc
    else go (i + 1) acc
  in
  go 0 []

(** The words that may stand between a comment and the name it documents. *)
let keywords =
  [ "Definition"; "Fixpoint"; "CoFixpoint"; "Inductive"; "CoInductive"; "Variant"; "Record"; "Structure";
    "Class"; "Instance"; "Let"; "Program"; "Local"; "Global"; "Polymorphic"; "Monomorphic"; "Cumulative";
    "NonCumulative"; "Private"; "Module"; "Type"; "Declare"; "Import"; "Export"; "Axiom"; "Axioms";
    "Parameter"; "Parameters"; "Conjecture"; "Conjectures"; "Hypothesis"; "Hypotheses"; "Variable";
    "Variables"; "Theorem"; "Lemma"; "Remark"; "Fact"; "Corollary"; "Proposition"; "Property"; "Example";
    "Canonical"; "Coercion"; "Primitive"; "Symbol"; "Symbols"; "Scheme"; "with" ]

let is_ident_char c =
  match c with
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
  | c -> Char.code c >= 128

let attaches s ~from ~at =
  let rec go i =
    if i >= at then i = at
    else
      match s.[i] with
      | ' ' | '\t' | '\n' | '\r' | '|' -> go (i + 1)
      | '(' when opens_comment s i -> (not (opens_doc s i)) && go (skip_comment s (i + 2))
      | '#' when i + 1 < at && s.[i + 1] = '[' -> (
        match String.index_from_opt s i ']' with
        | Some j when j < at -> go (j + 1)
        | _ -> false )
      | c when is_ident_char c ->
        let j = ref i in
        while !j < at && is_ident_char s.[!j] do incr j done;
        List.mem (String.sub s i (!j - i)) keywords && go !j
      | _ -> false
  in
  from <= at && at <= String.length s && go from

(** {2 [.glob] definitions} *)

type kind =
  | Value
  | Module

type definition = {
  kind : kind;
  position : int;
  name : KerName.t;
}

let dirpath_of_string s = DirPath.make (List.rev_map Id.of_string (String.split_on_char '.' s))

(** The module path [labels] name below [mp]. *)
let below mp labels = List.fold_left (fun mp l -> MPdot (mp, Label.make l)) mp labels

(** The kernel name a definition line's section path and name stand for in
    the library [lib].  A module is named relative to the library, a value
    under its section path (relative too, or [<>] at the top). *)
let kernel_name lib kind secpath name =
  let path = String.split_on_char '.' name in
  match (kind, List.rev path) with
  | Module, last :: rev_mods -> Some (KerName.make (below (MPfile lib) (List.rev rev_mods)) (Label.make last))
  | Value, [last] ->
    let mods = if String.equal secpath "<>" then [] else String.split_on_char '.' secpath in
    Some (KerName.make (below (MPfile lib) mods) (Label.make last))
  | _ -> None

let kind_of_tag = function
  | "mod" | "modtype" -> Some Module
  | "binder" | "not" | "lib" | "sec" | "abbrev" | "scheme" | "thm" | "prf" -> None
  | tag when String.starts_with ~prefix:"var" tag -> None
  | _ -> Some Value

(** The definition a [.glob] line states, if it states one of a
    declaration: [kind start:stop secpath name]. *)
let definition_of_line lib line =
  match String.split_on_char ' ' line with
  | [tag; span; secpath; name] when line <> "" && line.[0] <> 'R' -> (
    match (kind_of_tag tag, String.index_opt span ':') with
    | Some kind, Some colon -> (
      match int_of_string_opt (String.sub span 0 colon) with
      | Some position when not (String.equal name "<>") -> (
        try Option.map (fun name -> {kind; position; name}) (kernel_name lib kind secpath name)
        with CErrors.UserError _ | Invalid_argument _ -> None )
      | _ -> None )
    | _ -> None )
  | _ -> None

let definitions glob =
  match String.split_on_char '\n' glob with
  | digest :: file :: lines when String.starts_with ~prefix:"DIGEST " digest && String.starts_with ~prefix:"F" file
    -> (
    let digest = String.sub digest 7 (String.length digest - 7) in
    match dirpath_of_string (String.sub file 1 (String.length file - 1)) with
    | lib -> Some (lib, (if String.equal digest "NO" then None else Some digest), List.filter_map (definition_of_line lib) lines)
    | exception (CErrors.UserError _ | Invalid_argument _) -> None )
  | _ -> None

(** {2 A library's comments} *)

module Kn_table = Hashtbl.Make (struct
  type t = KerName.t

  let equal = KerName.equal
  let hash = KerName.hash
end)

type library = {
  values : string Kn_table.t;
  modules : string Kn_table.t;
  positions : int Kn_table.t;  (** where each value's name is first written *)
  file : string option;
}

let empty_library = {values = Kn_table.create 0; modules = Kn_table.create 0; positions = Kn_table.create 0; file = None}

(** [preceding cs pos] is the last comment of [cs] (sorted, an array) that
    ends at or before [pos]. *)
let preceding cs pos =
  let rec search lo hi =
    (* invariant: every comment below [lo] ends at or before [pos], every
       one from [hi] on after it *)
    if lo >= hi then if lo = 0 then None else Some cs.(lo - 1)
    else
      let mid = (lo + hi) / 2 in
      if cs.(mid).stop <= pos then search (mid + 1) hi else search lo mid
  in
  search 0 (Array.length cs)

(** Whether [c] opens with a rocqdoc heading ([* Title], [** Subtitle]):
    it titles a section of the file, not the declaration after it. *)
let is_heading c =
  let b = String.trim c.body in
  let rec stars i = if i < String.length b && b.[i] = '*' then stars (i + 1) else i in
  let k = stars 0 in
  k > 0 && k < String.length b && b.[k] = ' '

(** Whether only whitespace and ordinary comments come before [c]. *)
let opens_file s c = attaches s ~from:0 ~at:c.start

let library ~glob ~source ~source_digest =
  match definitions glob with
  | Some (_, Some digest, defs) when String.equal digest source_digest ->
    let cs = Array.of_list (comments source) in
    let values = Kn_table.create 64 and modules = Kn_table.create 8 and positions = Kn_table.create 64 in
    let documented = Hashtbl.create 64 in
    List.iter
      (fun d ->
        if d.kind = Value && not (Kn_table.mem positions d.name) then Kn_table.add positions d.name d.position;
        match preceding cs d.position with
        | Some c when (not (is_heading c)) && attaches source ~from:c.stop ~at:d.position ->
          Hashtbl.replace documented c.start ();
          let table = match d.kind with Value -> values | Module -> modules in
          if not (Kn_table.mem table d.name) then Kn_table.add table d.name c.body
        | _ -> () )
      defs;
    let file =
      if Array.length cs > 0 && opens_file source cs.(0) && not (Hashtbl.mem documented cs.(0).start) then
        Some cs.(0).body
      else None
    in
    {values; modules; positions; file}
  | _ -> empty_library

let value_in l kn = Kn_table.find_opt l.values kn
let module_in l kn = Kn_table.find_opt l.modules kn
let file_in l = l.file
let position_in l kn = Kn_table.find_opt l.positions kn

(** {2 Finding a library's files} *)

let read_file path =
  try
    let ic = open_in_bin path in
    Fun.protect ~finally:(fun () -> close_in ic) (fun () -> Some (really_input_string ic (in_channel_length ic)))
  with Sys_error _ | End_of_file -> None

(** The path, without extension, of the [.vo] of the library [dp]: where a
    loaded library was found, or, for the library being compiled, which has
    no [.vo] yet, the directory its logical prefix is bound to. *)
let library_base dp =
  match Loadpath.locate_absolute_library dp with
  | Ok vo -> Some (Filename.remove_extension vo)
  | Error _ -> (
    match DirPath.repr dp with
    | [] -> None
    | last :: rev_prefix ->
      List.find_map
        (fun lp ->
          let base = Filename.concat (Loadpath.physical lp) (Id.to_string last) in
          if Sys.file_exists (base ^ ".glob") then Some base else None )
        (Loadpath.find_with_logical_path (DirPath.make rev_prefix)) )
  | exception (CErrors.UserError _ | Not_found) -> None

(** The comments of the library [dp], read from its files.  The [.glob] of
    the library being compiled is still open for writing: what was written
    of it so far, which is every declaration before the extraction command,
    is flushed first. *)
let read_library dp =
  match library_base dp with
  | None -> empty_library
  | Some base -> (
    if DirPath.equal dp (Lib.library_dp ()) then flush_all ();
    match (read_file (base ^ ".glob"), read_file (base ^ ".v")) with
    | Some glob, Some source -> library ~glob ~source ~source_digest:(Digest.to_hex (Digest.string source))
    | _ -> empty_library )

(** The libraries read so far in this extraction. *)
let libraries : (DirPath.t, library) Hashtbl.t = State.table State.Extraction 16

let library_of dp =
  match Hashtbl.find_opt libraries dp with
  | Some l -> l
  | None ->
    let l = read_library dp in
    Hashtbl.add libraries dp l;
    l

(** The library a kernel name was declared in, if it is a file's. *)
let rec file_of = function
  | MPfile dp -> Some dp
  | MPdot (mp, _) -> file_of mp
  | MPbound _ -> None

let find query kn = Option.bind (file_of (KerName.modpath kn)) (fun dp -> query (library_of dp) kn)

(** {2 Queries} *)

(** The user and the canonical kernel name of the inductive block [mind]'s
    member labelled [l]: an inductive or constructor is named in its block's
    module. *)
let names_of_mind mind l =
  let named kn = KerName.make (KerName.modpath kn) l in
  let user = named (MutInd.user mind) and canonical = named (MutInd.canonical mind) in
  if KerName.equal user canonical then [user] else [user; canonical]

(** [k] of the [i]th inductive of the block [mind]; nothing for a block the
    environment does not hold, as one declared in a functor's body. *)
let packet mind i (k : Declarations.one_inductive_body -> _) =
  let env = Global.env () in
  if Environ.mem_mind mind env then k (Environ.lookup_mind mind env).mind_packets.(i) else []

let kernel_names = function
  | GlobRef.ConstRef c ->
    let user = Constant.user c and canonical = Constant.canonical c in
    if KerName.equal user canonical then [user] else [user; canonical]
  | IndRef (mind, i) -> packet mind i (fun p -> names_of_mind mind (Label.of_id p.mind_typename))
  | ConstructRef ((mind, i), j) -> packet mind i (fun p -> names_of_mind mind (Label.of_id p.mind_consnames.(j - 1)))
  | VarRef _ -> []

let of_global r = List.find_map (find value_in) (kernel_names r)

let of_module = function
  | MPdot (mp, l) -> find module_in (KerName.make mp l)
  | MPfile _ | MPbound _ -> None

let of_library dp = file_in (library_of dp)

let declared_before r ~before =
  match (kernel_names r, kernel_names before) with
  | kn :: _, kn' :: _ -> (
    match (file_of (KerName.modpath kn), file_of (KerName.modpath kn')) with
    | Some dp, Some dp' when DirPath.equal dp dp' -> (
      let l = library_of dp in
      match (position_in l kn, position_in l kn') with
      | Some p, Some p' -> p < p'
      | _ -> false )
    | Some _, Some _ -> true
    | _ -> false )
  | _ -> false
