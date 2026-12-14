# su3_letter — 2026-12-14

Tom, 2026-12-14: "put it all in the tree". Part 5 (colour) of `RH.HeckeGauge`: the `SU(3)` matrix model with one bosonic
adjoint letter of fugacity `r`, the rank-2 analogue of the `SU(2)` one-letter law that `RH.HeckeAngleLaw` proves is the
Hecke angle law at `r = 1/q`.

The Lean proves only the cheap parts (`RH.HeckeGauge.rank2_vacuum`, `adjoint_letter_centre`, `monomial_centre`,
`zero_triality`); the partition function and the moments need Weyl integration on the 2-torus and are computed here.
Earlier runs: none computed an `SU(3)` one-letter integral (`2026-12-14_hecke_angle_law` is the `SU(2)` law).

## Proposal (written before the run)
- QUESTION: For `r = 1/2, 1/3, 1/7`, what are `Z(r) = ∫ dU / det_adj(1 − rU)` over `SU(3)` and the normalised moments
  `⟨χ_λ⟩ = ∫ χ_λ dU / det_adj(1 − rU) / Z` for the irreps `(1,0), (1,1), (3,0), (2,1), (2,2), (4,1), (3,3)` (Dynkin
  labels)?
- HYPOTHESIS: `Z = 1/((1 − r²)(1 − r³))` (two invariants, `tr Φ²` and `tr Φ³`); `⟨χ_(1,1)⟩ = r + r²`,
  `⟨χ_(3,0)⟩ = r³`, `⟨χ_(2,2)⟩ = r² + r³ + r⁴`, `⟨χ_(3,3)⟩ = r³ + r⁴ + r⁵ + r⁶`; the triality-nonzero irreps `(1,0)` and
  `(2,1)` have `⟨χ⟩ = 0` (the centre `ℤ/3` fixes the adjoint letter). All to `1e−9`. `(4,1)` has no prediction.
- REFUTES: any of these off by more than `1e−9`; the Haar mass off `1` by more than `1e−9` is a stop (the quadrature is
  wrong).
- NODES: (none)

## Run
- command: `sage -python compute/sage/su3_letter/su3_letter.py > compute/receipts/2026-12-14_su3_letter/log.txt`
- python: Sage's Python 3.14.3 with numpy 2.4.4 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: 9502b157b25fc17d29e6eb58664601e20cdc609f (script and this file uncommitted at the run)
- parameters: the maximal torus `(a, b, −a − b)` of `SU(3)` on a `360 × 360` periodic grid (the trapezoid rule, spectrally
  accurate for these trigonometric polynomials over a positive smooth denominator); Haar as the Weyl density
  `|Δ|²/6`; `det_adj(1 − rU) = (1 − r)² ∏_{i ≠ j}(1 − r z_i/z_j)`; characters by the bialternant formula (Schur
  polynomials of the shifted partitions `(1,0,0), (2,1,0), (3,0,0), (3,1,0), (4,2,0), (5,1,0), (6,3,0)`). The script is
  the reader's check, copied without change.
- wall time: 0.5 s
- log: log.txt. One run. The script prints 10 decimals; the comparisons below are at that precision.
