# turyn — 2026-12-14

Tom, 2026-12-14: "are we sure the golay codes isn't openAI tensors just arranged that way", then "Yes, build it".

The Lean is `Vendor/Whole/Dec14/Turyn/Turyn.lean` (`RH.Turyn`). This run checks its statements numerically, finds the
permutations and certificates it uses, and checks what the Lean cites rather than proves: that the Turyn lattice is the
Leech lattice, and that the twist's Walsh coefficients are Kloosterman sums sized by Hasse's bound. Earlier runs on the
same objects: `2026-12-14_code_ladder` (Golay weights, Duursma zeta), `2026-12-14_code_descent` (Reed–Muller tower),
`2026-12-14_prime_ladder` (QR(23) = Golay). None built Golay from Hamming codes or Leech from E8s.

## Proposal (written before the run)
- QUESTION: (1) Is Golay three copies of the rung-3 code `H` (OpenAI's tensor) glued by `(a + x, b + x, a + b + x)`,
  with one copy relabelled by field inversion `π` on `F₈ = F₂[α]/(α³ + α + 1)`? (2) Is the same glue on lattices, with
  two copies of `√2 E8` inside the tree's E8 meeting in `2E8`, the Leech lattice?
- HYPOTHESIS: `H ∩ π(H) = {0, 𝟙}`; `π(H)` is the extended cyclic code of `1 + x² + x³` (and `H` that of `1 + x + x³`);
  `π` is APN with Walsh spectrum `{0, ±4}`; `T = {(a + x, b + x, a + b + x)}` has weights `1 + 759 + 2576 + 759 + 1` and is
  the tree's `⟨golayGen⟩` under one coordinate permutation; without the twist the same glue has 42 words of weight 4. For
  lattices: `Λ = {(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ B}` with `¼ u·u'` has Gram determinant 1, is even, has
  minimum norm 4 with 196560 minimal vectors, and is isometric to the Leech lattice built from Sage's own Golay code.
- REFUTES: any of these fails. Stop (a Lean statement contradicted): `inv8`, `turynSigma` or `turynMask` differ from the
  Lean's; the shortest Weyl word moving `A` off itself has length other than 4; the Turyn basis Gram matrix is not
  integral or not of determinant 1.
- NODES: (none)

## Run
- command: `sage -python compute/sage/turyn/turyn.py > compute/receipts/2026-12-14_turyn/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04), PARI through cypari2
- machine: Darwin arm64
- repo commit: d1b13bf8da3de9cb3af02f37c55c73cf9bc1b97a (script, Lean module and this file uncommitted at the run)
- parameters: none; everything is exhaustive (all 16 words of `H`, all 1344 affine maps, all 4096 words of `T`); the
  lattice counts are PARI `qfminim` up to norm 6; the isometry is PARI `qfisom`
- wall time: 7.3 s (15 s with Sage start-up)
- log: log.txt. Run twice: the first run printed every check `ok` and the verdict, then crashed on the final timing line
  (a variable name reused); the timer was renamed and the script rerun. The log here is the second run.
- The certificates in the Lean (`KA`, `KB`, `certM`, `certRA`, `certRB`, `leechG`, `leechGinv`, `leechU`, the cyclic
  change-of-basis matrices, `turynR`) were produced by scratch Sage scripts in the session scratchpad; the Lean checks
  every one of them by `decide +kernel`, so they need no receipt of their own. This script recomputes the ones that carry
  meaning (`inv8`, `turynSigma`, `turynMask`, `KA`, `KB`, the Turyn basis and its Gram matrix).
