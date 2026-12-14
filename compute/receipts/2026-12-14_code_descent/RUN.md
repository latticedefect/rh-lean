# code_descent — 2026-12-14

Tom, 2026-12-14: "build it can you go down from e8 to z2"; "this is the sthuka"; "and it should go up from there".

The Lean is `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean` (`RH.CodeDescent`). This run checks its counts, designs and
q-expansions against Sage's own implementations (Reed–Muller and Golay codes, block designs, `delta_qexp`,
`eisenstein_series_qexp`), none of which share code with the Lean, and extends the finite checks past where the Lean
stops. Earlier runs of related checks: `2026-12-14_code_ladder` (Golay and Hamming weight distributions, Duursma zeta),
`2026-12-14_e8_anisotropy` (E8 shells and the degree-8 defect).

## Proposal (written before the run)
- QUESTION: Do Sage's codes, designs and modular forms agree with every number the module states? (1) `RM(r, m)` for
  `m ≤ 7`, all `r ≤ m`: dimension `∑_{i≤r} C(m, i)`, minimum distance `2^{m−r}`, dual `= RM(m − r − 1, m)`, self-dual
  exactly when `m = 2r + 1`, middle codes doubly even at `m = 3, 5, 7`; the index formula
  `([ℤⁿ : L]² = 2ⁿ ⟺ m = 2r + 1`). (2) Construction A of `RM(1, m)`: minimal `y · y` and the number of minimal
  vectors for `m = 0..4` by brute force (`2, 4, 24, 240, 32`), determinant `[ℤⁿ : Λ]²/2ⁿ = 1/2, 1/4, 1/4, 1, 64`, and
  which `Λ_m` have odd dot products. (3) Weight enumerators of `RM(1, m)`, `m = 0..7`, against
  `x^{2^m} + (2^{m+1} − 2)(xy)^{2^{m−1}} + y^{2^m}`. (4) Hamming's weight-4 words a 3-(8, 4, 1) design and not a
  4-design; Golay's octads a 5-(24, 8, 1) design and not a 6-design (Sage `IncidenceStructure.is_t_design`). (5) The
  pair harmonics: harmonic (Bachoc's condition checked on every `(j − 1)`-set), `f̃ = f`, Hamming degree-4 sum `8`,
  Golay degree-6 sum `6`; random harmonics of degree `1..3` (Hamming) and `1..5` (Golay), built as random combinations
  of pair functions, sum to `0` on the design. (6) With `x = θ₃(2τ)`, `y = θ₂(2τ)`: `W₈ → E₄`, `φ₂₄ → 16Δ`,
  `W_Golay → E₄³ − 672Δ`, to `q^{11}` (the Lean range) and on to `q^{40}`; `q¹` of the Golay image `48`. (7)
  `τ(p)² ≤ 4p¹¹` and `θ_p = arccos(τ(p)/(2p^{11/2}))` for `p = 2, 3, 5, 7, 11` (the Lean range) and all `p < 200`.
- HYPOTHESIS: every check agrees, and the extensions continue the pattern (no failure up to `m = 7`, `q^{40}`, `p < 200`).
- REFUTES: any disagreement at a parameter beyond the Lean range (it would mark the Lean's general statement or its
  reading as wrong there). Stop (a Lean statement contradicted): any disagreement inside the Lean range: an RM
  dimension, distance, dual or self-duality at `m ≤ 7`; a count `2, 4, 24, 240, 32`; a determinant; an enumerator; a
  design; a harmonic sum `8`, `6` or `0`; a `q`-coefficient to `q^{11}`; a Ramanujan bound at `p ≤ 11`.
- NODES: (none)

## Run
- command: `sage -python compute/sage/code_descent/code_descent.py > compute/receipts/2026-12-14_code_descent/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9)
- machine: Darwin arm64
- repo commit: abd12dd667afe2eb5ecdea3903ffd2be66e5e3c1 (script, Lean module and this file uncommitted at the run)
- parameters: RM codes for `m = 0..7`, all `r ≤ m`, built from monomials and compared with Sage's linear algebra
  (`row_space`, `complement`) and `codes.ReedMullerCode` (dimension); minimum distance by Sage's `LinearCode` only for
  dimension `≤ 22`; doubly-even check on all words for `RM(1, 3)` and `RM(2, 5)`, on 200000 random words for `RM(3, 7)`;
  lattice shells by brute force over `y · y ≤ 4`; designs by `IncidenceStructure.is_t_design`; the Golay code from the
  Lean's twelve masks (`RH.CodeLadder.golayMask`); 20 (Hamming) and 5 (Golay) random harmonics per degree, each a random
  integer combination of 4 random pair functions, random seed 20261214; theta series to `s^{160}` (`q^{40}`); `τ` from
  Sage's `delta_qexp(200)`
- wall time: 13.8 s (about 17 s with start-up)
- log: log.txt. The script was run twice. Run 1 drew a fresh random function for every block inside the harmonic block
  sums (a script bug: each sum was not over one harmonic), so the 8 "random harmonics sum to 0" lines failed there;
  nothing else differed. Run 2 fixes one harmonic per trial (marked in the script); its log is log.txt. The proposal is
  unchanged.
