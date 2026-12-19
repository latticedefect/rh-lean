# seth_wilson_notes (2026-12-18)

Tom, 2026-12-18: "read these notes from seth.. is it already proved or what can we learn", "we have his repo anything
worth useing?", "so just look at recent branches".

- `READING.md`: the reading. It has the verdict, every equation of the eight notes accounted for, his proof of the open
  Wilson-Hecke half mapped onto `RH.WilsonBessel` (with two Lean link tests that compile), and what his two live
  branches hold for us.
- `pdf/`: the eight notes (Seth Schultz, 15 December 2026). `Wilson-Hecke.pdf` is the one about rh-lean.
- `check_seth_notes.py` and `check_seth_notes.out`: a quick test of every checkable formula, 41 checks, all pass.
  Run with `sage -python check_seth_notes.py > check_seth_notes.out`.
- `ym_branch_a85548f47b/`: files read from his `yang-mills` branch at `a85548f47b` (fetched through the GitHub API, not
  cloned). They are not built and not in the tree.

No Lean module here. The open statement this reading bears on is `RH.WilsonBessel.WilsonBelowEdgeFromThree`.
