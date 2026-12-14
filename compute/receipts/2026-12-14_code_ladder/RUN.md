# code_ladder — 2026-12-14

Tom, 2026-12-14: "Yes, build both" (the code ladder: the shtuka's rungs at every dimension 8k from binary codes, in the
tree; "put it all in the tree").

The Lean is `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean` (`RH.CodeLadder`). This run re-derives its data in Sage,
independently of the Lean, and reads the Lean file's own literals (generator rows, masks, zeta coefficient lists) to
check them. Earlier runs of the idea: none in `compute/receipts/` for codes; the Duursma numbers were last written in
`intake/raw/plans_2026-11-22/hecke_touch/CodesLight.lean` (reference only, not trusted, not used by this run).

## Proposal (written before the run)
- QUESTION: Re-derived in Sage, do the statements of `RH.CodeLadder` hold? (a) Weight distributions of Hamming `[8,4,4]`,
  Hamming², Hamming³, `d16+`, Golay `[24,12,8]` (Sage's own `codes.GolayCode`, checked to be the same code as the Lean
  `golayGen` rows). (b) Duursma's zeta polynomial by Sage's `zeta_polynomial()` against the Lean coefficient lists, and
  the decomposition `D·A_w = Σ c_i M_{n,d+i}(w)` with the Lean formula for the formal MDS counts. (c) The code RH: `|T|²`
  of every zero of `P`; a real zero of Hamming³'s `P` in `(0.518, 0.519)`; the `μ = 1/T + 2T` reductions
  (`R(μ) = 13μ⁵ + 78μ⁴ + 130μ³ − 118μ − 36` for Golay, `(μ + 2)(μ² − 2μ − 2)(μ² + 2μ − 2)` for Hamming²) and the five
  Golay roots in the Lean brackets. (d) Construction A: the determinant of the `½`-form and the number of vectors with
  `x·x = 4` for E8^k (k = 1, 2, 3), `d16+` and Golay, and the Lean Golay certificate (`golayB`, `golayG`, `golayGinv`).
  (e) The theta map the docstring cites: `W(θ₃(2τ), θ₂(2τ))` against `E₄` (Hamming), `E₄²` (Hamming², `d16+`), `E₄³`
  (Hamming³), `E₄³ − 672Δ` (Golay), and `φ₂₄ ↦ 16Δ`, to `q^30`.
- HYPOTHESIS: every check holds exactly (integers and rationals exact; zeros to 1e−40); Golay has 48 vectors with
  `x·x = 4`, E8^k has 240k, `d16+` 480; every `|T|²` is `1/2` except two real zeros of Hamming³.
- REFUTES (stop, a Lean statement contradicted): any mismatch in (a)–(d); a zero of Hamming, Hamming² or Golay off
  `|T|² = 1/2`; no sign change of Hamming³'s `P` on `(0.518, 0.519)`; any Golay root of `R` outside its bracket. A
  mismatch in (e) refutes only the docstring's cited correspondence, not a theorem.
- NODES: (none)

## Run
- command: `sage -python compute/sage/code_ladder/code_ladder.py > compute/receipts/2026-12-14_code_ladder/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: 62ee24a1bd473fc8d5372c367054ed947f727368 (script, Lean module and this file uncommitted at the run)
- parameters: exact arithmetic over `QQ`, `ZZ`, `GF(2)`; zeros of `P` in `ComplexField(200)`, on the circle when
  `||T|² − 1/2| < 1e−40`; norm-2 counts by `QuadraticForm(ZZ, B Bᵀ).representation_number_list(3)` on a Hermite basis
  of Construction A; theta series to `q^30` with `x = Σ u^{4m²}`, `y = Σ u^{(2m+1)²}`, `u = q^{1/4}`. The script reads
  the Lean file's literals (`hamGen`, `d16Gen`, `golayGen`, `golayMask`, `golayB`, `golayG`, `golayGinv`, the four
  `IsDuursma` coefficient lists) rather than retyping them.
- wall time: 0.6 s inside the script (3.8 s with Sage start-up)
- log: log.txt. One run.
