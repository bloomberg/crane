(lang dune 3.13)
(name rocq-crane)

(using coq 0.8)

(formatting
 (enabled_for ocaml))

(package
 (name rocq-crane)
 (depends
   (ocaml (and (>= 5.4.1) (< 5.5)))
   (coq (and (>= "9.3~") (< "9.4~")))
   (rocq-core (and (>= "9.3~") (< "9.4~")))
   (rocq-stdlib (>= "9.0~"))
   (coq-ext-lib (>= "0.13.0"))
   (coq-color (>= "1.8.0"))
   (ocaml-lsp-server :with-dev-setup)))
