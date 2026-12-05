# Theorem statements sent to prove2me

One file per platform theorem, named `Thm_<theorem_name>.lean`, holding the
formal statement alone: the declaration ends in `:= by sorry`, exactly as the
platform stores it. The proof of each one is the file of the same name under
`../Solutions/`, and the definitions its statement mentions are under
`../Definitions/`.

These files are not library modules and are not built by the repository; the
library is `gravitation/`. Like the platform, a statement here imports the
definition bundle it needs (`import Definitions.Def_<name>`) and nothing from
the library.

A `sorry` in this directory is the statement of an open problem, not a gap in a
proof: every theorem listed here has an accepted proof in `../Solutions/`, and
the status of each platform object is recorded in `../Solutions/README.md`.
