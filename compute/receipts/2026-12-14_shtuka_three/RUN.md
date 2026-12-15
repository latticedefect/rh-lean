# shtuka_three — 2026-12-14

Tom, 2026-12-14: "Yes, build them" (the rank-24 member of the shtuka family, `shtukaThree : Shtuka 3`).

The Lean is `Vendor/Whole/Dec14/ShtukaThree/ShtukaThree.lean` (`RH.ShtukaThree`). Its 2-neighbour table at `p = 2` is
cited data (Chenevier–Lannes); the kernel checks there are row sums, reciprocity, the full characteristic polynomial
through 24 integer eigenvectors, and the Leech row. This run (A) repeats those checks on the source file itself,
confirms the Lean literal is the source's `p = 2` table entry by entry, and checks the odd-prime hypothesis
`NiemeierOdd` on the source's tables at `p = 3, …, 31`; and (B) checks the table independently of the source, by
building Kneser 2-neighbours from scratch.

## Proposal (written before the full run; a smoke test with 30 and 50 samples per class ran first, to time it)
- QUESTION: Is the table `nbr24Two` in the Lean the Chenevier–Lannes `p = 2` table, and is it the 2-neighbour matrix of
  the Niemeier genus: do 2-neighbours constructed from `D₂₄⁺`, identified by root system, fall into the classes with the
  table's frequencies, row by row, for all 24 classes? Do the odd-prime tables satisfy `NiemeierOdd`?
- HYPOTHESIS: (A) all exact checks hold; (B) with 10000 neighbours per class, no neighbour lands in a class where the
  table has 0, every entry with expected count ≥ 5 is within |z| ≤ 4.5 (168 of the 216 nonzero entries), and the pooled
  rare entries (expected < 5) agree within Poisson error.
- REFUTES: any exact check false (stop: the Lean table or its kernel checks would be wrong); in (B) an observed
  neighbour in a class the table gives 0, or |z| > 4.5 on an entry with expected ≥ 5, or a class not reachable.
- NODES: `NiemeierOdd` (hypothesis in the Lean; checked here on `p ≤ 31` only).

## Run
- command: `sage -python -I compute/sage/shtuka_three/shtuka_three.py NEIGHBLIST Vendor/Whole/Dec14/ShtukaThree/ShtukaThree.lean 10000 20261214 > compute/receipts/2026-12-14_shtuka_three/log.txt`
- NEIGHBLIST: `http://gaetan.chenevier.perso.math.cnrs.fr/niemeier/neighblist`, 199552 bytes, sha256
  `842980b8e08428e8887ae699562dd5e10987b86df3cd92aa52f0d11fa85627ef` (fetched 2026-12-14, kept outside the repository in
  the session scratchpad, read as data only; the script prints the hash it read)
- python: Sage's Python (SageMath 10.9, 2026-05-04), PARI via `sage.all.pari` (`qflllgram`, `qfminim`)
- machine: Darwin arm64
- repo commit: dfcd97493a1a6b0b7208e93154f3e0c30fae7048 (script, Lean module and this file uncommitted at the run)
- parameters: 10000 neighbours per class, seed 20261214; a uniformly random nonzero isotropic class `x ∈ L/2L`
  (`x·x ≡ 0 mod 4`, rejection from uniform `{0,1}²⁴`), lifted to `v ≡ x (mod 2L)` with `v·v ≡ 0 mod 8`, neighbour
  `L_v + ℤ v/2` by Hermite normal form, LLL-reduced; class by (number of roots, number of irreducible components of the
  root system), which separates the 24 classes; the first representative of each class is the first neighbour found in
  it; classes not reached by the first pass are found by extra draws from the class with the largest table entry into
  them (not counted)
- wall time: 716 s (12 min 1 s with start-up); the last line of log.txt is the shell's `time`
- log: log.txt
