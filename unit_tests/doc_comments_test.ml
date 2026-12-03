(* Doc comments associated with declarations by their [.glob] positions
   ({!Base.Doc_comments}). *)

open Crane_plugin
open Names
module D = Base.Doc_comments

let check name cond =
  if not cond then (
    Printf.eprintf "doc_comments: %s\n" name;
    exit 1 )

let source =
  String.concat "\n"
    [ "(** The file. *)";
      "Require Import X.";
      "(** Adds. *)";
      "Definition add := 0.";
      "(* not a doc comment *)";
      "Module A.";
      "  (** A's f. *)";
      "  #[local] Definition f := 0.";
      "  (** An inductive. *)";
      "  Inductive t := (** First. *) | C1 (** Second, \"*)\" in a string. *) | C2.";
      "End A.";
      "Module B.";
      "  (** B's f. *)";
      "  Definition f := 0.";
      "  Definition g := (** inside a body *) f.";
      "End B.";
      "(*** a banner, not doc ***)";
      "Definition h := 0.";
      "(** ** A section heading *)";
      "Definition k := 0." ]

let at needle =
  let n = String.length needle in
  let rec go i = if String.sub source i n = needle then i else go (i + 1) in
  go 0

(* The position of a name: just past the keyword that precedes it. *)
let name_at prefix name = at (prefix ^ name) + String.length prefix

let glob ?(digest = Digest.to_hex (Digest.string source)) defs =
  String.concat "\n"
    (("DIGEST " ^ digest) :: "FLib.File" :: List.map (fun (k, pos, sec, n) -> Printf.sprintf "%s %d:%d %s %s" k pos pos sec n) defs)

let defs =
  [ ("def", name_at "Definition " "add", "<>", "add");
    ("mod", name_at "Module " "A", "<>", "A");
    ("def", name_at "Definition " "f :=", "A", "f");
    ("ind", name_at "Inductive " "t", "A", "t");
    ("constr", name_at "| " "C1", "A", "C1");
    ("constr", name_at "| " "C2", "A", "C2");
    ("binder", name_at "| " "C2", "<>", "x:1");
    ("mod", name_at "Module " "B", "<>", "B");
    ("def", name_at "  Definition " "f := 0.\n  Definition g", "B", "f");
    ("def", name_at "Definition " "g", "B", "g");
    ("def", name_at "Definition " "h", "<>", "h");
    ("def", name_at "Definition " "k", "<>", "k");
    ("R12:13", 0, "Lib.File", "<> add def") ]

let lib = DirPath.make (List.rev_map Id.of_string ["Lib"; "File"])
let mp = function [] -> MPfile lib | ms -> List.fold_left (fun mp m -> MPdot (mp, Id.of_string m)) (MPfile lib) ms
let kn ms l = KerName.make (mp ms) (Id.of_string l)

let () =
  let cs = D.comments source in
  check "comments found, banner and plain comments skipped" (List.length cs = 9);
  check "comment body" ((List.hd cs).body = " The file. ");
  check "a string's *) does not close a comment"
    (List.exists (fun (c : D.comment) -> c.body = " Second, \"*)\" in a string. ") cs);
  check "attaches through a keyword and an attribute"
    (D.attaches "(** d *) #[local] Definition f" ~from:8 ~at:(String.length "(** d *) #[local] Definition "));
  check "does not attach past an identifier" (not (D.attaches "(** d *) x Definition f" ~from:8 ~at:22));
  check "does not attach past a sentence" (not (D.attaches "(** d *) . f" ~from:8 ~at:11));
  let l = D.library ~glob:(glob defs) ~source ~source_digest:(Digest.to_hex (Digest.string source)) in
  check "top-level definition" (D.value_in l (kn [] "add") = Some " Adds. ");
  check "A.f by identity" (D.value_in l (kn ["A"] "f") = Some " A's f. ");
  check "B.f by identity" (D.value_in l (kn ["B"] "f") = Some " B's f. ");
  check "inductive" (D.value_in l (kn ["A"] "t") = Some " An inductive. ");
  check "constructor after :=" (D.value_in l (kn ["A"] "C1") = Some " First. ");
  check "constructor after a bar" (D.value_in l (kn ["A"] "C2") = Some " Second, \"*)\" in a string. ");
  check "a comment in a body documents nothing" (D.value_in l (kn ["B"] "g") = None);
  check "a banner documents nothing" (D.value_in l (kn [] "h") = None);
  check "a heading documents nothing" (D.value_in l (kn [] "k") = None);
  check "undocumented module" (D.module_in l (kn [] "A") = None);
  check "file comment" (D.file_in l = Some " The file. ");
  let stale = D.library ~glob:(glob ~digest:"0123" defs) ~source ~source_digest:(Digest.to_hex (Digest.string source)) in
  check "a stale .glob documents nothing" (D.value_in stale (kn [] "add") = None && D.file_in stale = None);
  let no_digest = D.library ~glob:(glob ~digest:"NO" defs) ~source ~source_digest:"NO" in
  check "an unverifiable .glob documents nothing" (D.value_in no_digest (kn [] "add") = None);
  match D.definitions (glob defs) with
  | Some (dp, Some _, ds) ->
    check "library" (DirPath.equal dp lib);
    check "binders and references are not definitions" (List.length ds = 11);
    check "module named relative to the library"
      (List.exists (fun (d : D.definition) -> d.kind = D.Module && KerName.equal d.name (kn [] "B")) ds)
  | _ -> check "definitions parsed" false
