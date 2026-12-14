# su3_letter — results (2026-12-14)

VERDICT: positive

The hypothesis holds at all three fugacities to the 10 printed decimals (so within `1e−9`): the `SU(3)` one-adjoint-letter
partition function is `1/((1 − r²)(1 − r³))`, the triality-nonzero moments vanish, and the triality-zero moments are the
predicted polynomials. The Haar mass is `1.0` (no stop).

| r | Z | 1/((1 − r²)(1 − r³)) | ⟨χ_(1,0)⟩ | ⟨χ_(2,1)⟩ | ⟨χ_(1,1)⟩ = r + r² | ⟨χ_(3,0)⟩ = r³ | ⟨χ_(2,2)⟩ = r² + r³ + r⁴ | ⟨χ_(3,3)⟩ = r³ + ⋯ + r⁶ |
|---|---|---|---|---|---|---|---|---|
| 1/2 | 1.5238095238 | 1.5238095238 | 0 | 0 | 0.75 | 0.125 | 0.4375 | 0.234375 |
| 1/3 | 1.1682692308 | 1.1682692308 | 0 | 0 | 0.4444444444 | 0.0370370370 | 0.1604938272 | 0.0548696845 |
| 1/7 | 1.0238182261 | 1.0238182261 | 0 | 0 | 0.1632653061 | 0.0029154519 | 0.0237401083 | 0.0033999439 |

Post hoc (not in the proposal): the unpredicted `⟨χ_(4,1)⟩` (triality 0) is `0.09375, 0.0164609053, 0.0004759921`, which
is `r⁴ + r⁵` at all three (`3/32`, `4/243`, `8/16807`), read off this log and checked by hand; a fit at three points.

Read: `Z = 1/((1 − r²)(1 − r³))` says the adjoint letter of `SU(3)` has two independent invariants, `tr Φ²` and `tr Φ³`
(against one, `tr Φ²`, for `SU(2)`: `RH.HeckeAngleLaw.oneLetter_partition`). The vanishing of the triality-nonzero
moments is the centre `ℤ/3` acting trivially on the adjoint, the statement `RH.HeckeGauge.zero_triality` proves in the
abstract (a centre-fixed law, a function of triality `t` with `3 ∤ t`); the `SU(2)` case, odd moments zero, is
`RH.HeckeAngleLaw.moment_odd`. None of the `SU(3)` integrals is proved in Lean: they need Weyl integration on the 2-torus.
At `r = 1/q` the adjoint moment `r + r²` is `(q + 1)/q²`.
