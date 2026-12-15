# prime_ladder — 2026-12-14

Tom, 2026-12-14: "Yes, build them" (the prime ladder: Construction A of the extended quadratic-residue code QR(p),
p ≡ 7 mod 8, an even unimodular lattice of rank p + 1; "we should have it just needs to be wired").

The Lean is `Vendor/Whole/Dec14/PrimeLadder/PrimeLadder.lean` (`RH.PrimeLadder`). This run re-derives its statements in
Sage, independently of the Lean, for every prime p ≡ 7 (mod 8) below 200, and reads the Lean file's own literals
(`tau7`, `tau23`, `rho`, ym_gap's `sigma`) to check them. Earlier runs of the idea: `2026-12-14_code_ladder` (Hamming,
Golay, `d16+`; not QR codes), `2026-12-14_code_descent` (Reed–Muller). ym_gap's `scratch_golay/qr23.sage` (not an
rh-lean receipt) found `sigma` for p = 23 only. None checked QR(p) for general p.

## Proposal (written before the run)
- QUESTION: For every prime p ≡ 7 (mod 8), p < 200 (p = 7, 23, 31, 47, 71, 79, 103, 127, 151, 167, 191, 199), built
  exactly as `extQRGen p` (row k = indicator of Q + k, Q = {x² : x ≠ 0} mod p, then the parity digit at index p): (a)
  |Q| = (p − 1)/2, −1 ∉ Q, 2 ∈ Q, |Q ∩ (Q − d)| = (p − 3)/4 for every d ≠ 0; (b) every row has weight (p + 1)/2 ≡ 0
  (mod 4) and G Gᵀ = 0; (c) dim = (p + 1)/2 and the code equals its dual; (d) Construction A with ½ x·y: Gram matrix
  of a basis integral, even diagonal, det 1; (e) A₂ and A₄ (words of weight 2 and 4), by pair-sum collisions of the
  columns of G (a word e_a + e_b + e_c + e_d lies in the self-dual code iff the columns satisfy h_a + h_b = h_c + h_d),
  so the number of vectors with x·x = 4 is 2(p + 1) + 16 A₄; the minimum distance and full weight distribution by Sage
  where cheap (p ≤ 47); (f) the span of the shifts against Sage's `codes.QuadraticResidueCode(p, GF(2))` (equal, or
  equal after x ↦ −x) and the extension against `codes.ExtendedQuadraticResidueCode`; (g) the Lean literals: `tau7`
  carries QR(7)^ into the Lean `hamGen` code, `tau23` into the Lean `golayGen` code, `sigma ∘ rho = tau23`, the tree's
  `qrGenF` (Rung32 formula) spans the same code as `extQRGen 31`; (h) rank 32: QR(31)^ against `RM(2, 5)`: weight
  distributions and Sage's `is_permutation_equivalent`; (i) control: p ≢ 7 (mod 8), p < 60: the same construction is not
  self-orthogonal.
- HYPOTHESIS: (a)–(d) hold for all twelve primes; A₂ = 0 for all, A₄ = 14 at p = 7 and 0 for p ≥ 23 (so 240 roots at
  p = 7, 2(p + 1) after); d = 4, 8, 8, 12 at p = 7, 23, 31, 47; (f) equal up to x ↦ −x; (g) all hold; (h) the two
  rank-32 codes have the same weight distribution (1, 620, 13888, 36518, 13888, 620, 1 at 0, 8, …, 32) and are not
  permutation equivalent; (i) every control fails self-orthogonality.
- REFUTES (stop, a Lean statement contradicted): any of (a)–(d) failing for some p ≡ 7 (mod 8) (contradicts
  `four_mul_diffCount`, `wt_extQRGen`, `extQRGen_orth`, `qr_finrank`, `qr_selfDual`, `qr_evenUnimodular`); A₄ ≠ 0 at
  p = 23 or 31 (contradicts `qr23_minWeight`, `qr31_minWeight`); any failure in (g) (contradicts `qr7_eq_ham`,
  `qr23_eq_golay`, `sigma_comp_rho`, `qr31_eq_qrGenF`); permutation equivalence in (h) (contradicts the tree's
  `rank32_codes_differ`). A failure in (f) refutes only the docstring's identification with the cyclic QR code; a
  control that is self-orthogonal refutes only the reading that p ≡ 7 (mod 8) is needed.
- NODES: (none)

## Run
- command: `sage -python compute/sage/prime_ladder/prime_ladder.py > compute/receipts/2026-12-14_prime_ladder/log.txt`
- python: Sage's Python 3.14 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: c41f84fea52655bd040a8336d06c0158791b81df (script, Lean module and this file uncommitted at the run)
- parameters: exact arithmetic over `GF(2)`, `ZZ`, `QQ`; Construction A basis = Hermite normal form of the lifted code
  basis stacked on `2I`, Gram `B Bᵀ`, det of `B Bᵀ/2`; `A₂`, `A₄` by collisions of the pairwise xors of the columns of
  the code's basis (valid because the code is checked self-dual first, so it is the kernel of its basis); minimum
  distance (`minimum_distance()`) and full weight distribution (`weight_distribution()`) only for p ≤ 47 (a trial before
  the run had `minimum_distance()` still running after 3 minutes at p = 71, so it was not attempted beyond 47); the
  QR code by its generator polynomial `∏_{i∈Q} (x − αⁱ)`, `α = z^{(2^m − 1)/p}` in `GF(2^m)`, `m = ord_p(2)`;
  controls: every prime below 60 with p ≢ 7 (mod 8), p = 2 included.
- wall time: 375 s, almost all of it in Sage's `is_permutation_equivalent` for (h)
- log: log.txt. Two runs. The first stopped with a Python `TypeError` inside Sage's `codes.QuadraticResidueCode(47,
  GF(2))` (a Sage library error in `DuadicCodeOddPair`, which also prints a warning pointing to Sage issue #25896),
  after p = 7, 23, 31 had passed (a)–(e) and (f). The script was then changed only in (f): the QR code is built from its
  generator polynomial (the definition in Sage's own docstring) for every p, and the library constructors are compared
  where they run (they raise the same `TypeError` at p = 47, 71, 79, 103, 167, 191, 199; the log records each as a
  NOTE). The second run is the log here; (a)–(e), (g)–(i) are as proposed.
