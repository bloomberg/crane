(* Rocqdoc to Doxygen Markdown ({!Base.Doc_markup}). *)

open Crane_plugin
module M = Base.Doc_markup

let check name cond =
  if not cond then (
    Printf.eprintf "doc_markup: %s\n" name;
    exit 1 )

let resolve = function
  | "x" -> M.Parameter "x"
  | "new" -> M.Parameter "new_"
  | "f" -> M.Entity "Mod::f"
  | _ -> M.Code

let tr ?headings text = M.translate ?headings ~resolve text

let () =
  check "parameter" (tr "uses [x]" = ["uses @p x"]);
  check "parameter by its C++ name" (tr "[new] value" = ["@p new_ value"]);
  check "entity" (tr "calls [f]." = ["calls `Mod::f`."]);
  let stop text = M.translate ~full_stops:true ~resolve text in
  check "full stop added" (stop "calls [f]\n\nuses [x]" = ["calls `Mod::f`."; ""; "uses @p x."]);
  check "full stop kept" (stop "Done. Twice?" = ["Done. Twice?"]);
  check "no full stop after a colon or a list item" (stop "items:\n  - one" = ["items:"; "- one"]);
  check "other reference is code" (tr "[g y]" = ["`g y`"]);
  check "nested brackets" (tr "[f [x]]" = ["`f [x]`"]);
  check "code span holding a backtick" (tr "[a`b]" = ["``a`b``"]);
  check "reference across lines is one span" (tr "[g\n   y]" = ["`g y`"]);
  check "unmatched bracket is text" (tr "a [b" = ["a [b"]);
  check "emphasis" (tr "an _important_ word" = ["an *important* word"]);
  check "underscore inside a word" (tr "foo_bar_baz" = ["foo_bar_baz"]);
  check "code block"
    (tr "Example:\n[[\n  f x\n    = y\n]]\nafter" = ["Example:"; "@code"; "f x"; "  = y"; "@endcode"; "after"]);
  check "verbatim block" (tr "<<\nraw @x\n>>" = ["@code"; "raw @x"; "@endcode"]);
  check "inline verbatim" (tr "a <<b c>> d" = ["a `b c` d"]);
  check "list kept" (tr "items:\n  - one\n  - two" = ["items:"; "- one"; "- two"]);
  check "heading in a module" (tr ~headings:true "* Title\n\ntext" = ["## Title"; ""; "text"]);
  check "subheading" (tr ~headings:true "** Sub" = ["### Sub"]);
  check "no heading in a declaration" (tr "* item" = ["* item"]);
  check "html kept" (tr "a #<b>bold</b># b" = ["a <b>bold</b> b"]);
  check "latex dropped" (tr "a %\\alpha% b" = ["a  b"]);
  check "commands escaped" (tr "a \\n @b <c> & d" = ["a \\\\n \\@b \\<c\\> \\& d"]);
  check "lone hash and percent escaped" (tr "50% #" = ["50\\% \\#"]);
  check "a backtick in text is no code span" (tr "`{C A}" = ["\\`{C A}"]);
  check "blank lines tidied" (tr "\n\na\n\n\n\nb\n\n" = ["a"; ""; "b"]);
  check "CRLF and bare CR are line breaks" (tr "- a\r\n- b\r- c" = ["- a"; "- b"; "- c"]);
  check "prose lines rejoined up to a list item" (tr "a\nb\n- c\nd\n1. e" = ["a b"; "- c d"; "1. e"]);
  check "no line ends in a backslash" (List.for_all (fun l -> l = "" || l.[String.length l - 1] <> '\\') (tr "a\\\n[[\nb\\\n]]"));
  check "normalize_line_endings" (M.normalize_line_endings "a\r\nb\rc\n" = "a\nb\nc\n");
  check "safe_line marks a trailing backslash" (M.safe_line "a \\" = "a \\_");
  check "safe_line leaves other lines" (M.safe_line "a b" = "a b");
  check "empty reference" (tr "a [] b" = ["a [] b"]);
  check "code span ending in a backslash is padded" (tr "[a\\]" = ["` a\\ `"]);
  check "code ending a sentence inside is escaped tt" (tr "is [0 =? 0] or [a.b!]" = ["is <tt>0 =\\? 0</tt> or `a.b!`"]);
  check "tt code escapes as text" (tr "[a. <b>`]" = ["<tt>a\\. \\<b\\>\\`</tt>"]);
  check "escape" (M.escape "@\\<>&#%x" = "\\@\\\\\\<\\>\\&\\#\\%x")
