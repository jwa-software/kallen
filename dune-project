(lang dune 3.21)
(using rocq 0.11)

(name kallen)
(version 0.1.0)
(generate_opam_files true)
(opam_file_location inside_opam_directory)
(formatting (enabled_for dune ocaml))

(source (github jwa-software/kallen))
(license MIT)
(authors "Junzhe Wang")
(maintainers "Junzhe Wang <research@junzhewang.de>")

(package
 (name kallen)
 (synopsis "A three-valued calculus of Allen's interval relations over imprecise time, in Rocq")
 (description
  "KAllen formalises time points that are known only up to a range, and the thirteen interval relations of Allen over them, with answers in the strong three-valued logic of Kleene. It is built on the JW library.")
 (depends
  (rocq-core (and (>= 9.3) (< 9.4)))
  (rocq-jw (= 0.1.0))
  (ocamlformat (and :with-dev-setup (= 0.30.0))))
 (tags (rocq "logpath:KAllen")))
