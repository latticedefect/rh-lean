import SpherePacking.ModularForms.PhiTransform
import SpherePacking.ModularForms.PhiTransformLemmas
import SpherePacking.ModularForms.E2.Transform

/-!
# `SplitSquareDictionary` — the φ₀ split square and the E₂ anomaly, imported

Wrappers over the math.inc package's `S`-transform laws for `φ₀` (the
weight-0 quasimodular ratio `(E₂E₄ − E₆)²/Δ`, Blueprint Lemma 7.2) and
for `E₂` itself. Statements are literal applications of the package
theorems; fillers adjust name resolution only, reported verbatim.

## Dictionary (identification-grade, receipts on the spectral side)

`φ₀`'s `S`-transform splits into three pieces: the bare `φ₀ z` term, a
cross term with coefficient `12 = 2·6`, and a squared term with
coefficient `36 = 6²` — the SAME `6` that is `E₂`'s own anomaly
coefficient (`E₂(Sz) = z²(E₂z + 6/(πiz))`, `E2.Transform.E₂_S_transform`
below). Read as a split square: `φ₀ = (A/√Δ)²` for `A = E₂E₄ − E₆`, and
the `S`-transform of `A` picks up exactly one anomaly term `6E₄/(πiz)`
(the auxiliary `φ₂'`'s coefficient); squaring `A`'s transform is what
produces `12 = 2·6` (the cross term, linear in the anomaly) and
`36 = 6²` (the quadratic term, `φ₄'`'s coefficient) in `φ₀`'s transform.
The split square is thus the anomaly's OWN Cauchy product with itself —
one weight-2 correction term, read at quadratic order.

Window twins (the same split-square shape, read on the RH tree's own
objects): `ClassicalRH.Confluence.MirrorSplit.mirror_split_negative` —
the two-leg form `x ↦ 2⟨a,x⟩⟨b,x⟩` off the critical-line axis, the same
"linear cross term admits a negative direction, quadratic terms don't"
shape as the `12`-coefficient cross term above; and
`ClassicalRH.Confluence.ExplicitFormulaWindows.zeroTransform_sq`, the
window form's own squared assembly.

Crystal twin: `ClassicalRH.Confluence.GoldenCycleWitness.v1`/`v2` — the
Fricke swap differences `e₄−e₆` and `e₇−e₈` are themselves antisymmetric
splits (a "square root" pair) of the ±1 sectors, the same
antisymmetric-vs-symmetric assembly pattern as the anomaly's cross term
versus its bare square.
-/

namespace ClassicalRH.Confluence.SplitSquareDictionary

open scoped Real
open UpperHalfPlane

noncomputable section

/-- **The `φ₀` split square, `S`-transformed** (package `φ₀_S_transform`,
Blueprint Lemma 7.2): the cross-term coefficient `12` and the squared-term
coefficient `36` are the anomaly's own linear and quadratic Cauchy-product
terms. -/
theorem phi0_S_transform (z : ℍ) :
    φ₀ (ModularGroup.S • z) = φ₀ z - (12 * Complex.I) / (π * z) * φ₂' z -
      36 / (π ^ 2 * z ^ 2) * φ₄' z :=
  φ₀_S_transform z

/-- **The cleared-denominator form** of `phi0_S_transform` (package
`φ₀_S_transform_mul_sq`): multiply through by `z²` to expose the
`12`/`36` coefficients without the `z`-power denominators. -/
theorem phi0_S_transform_mul_sq (z : ℍ) :
    φ₀ (ModularGroup.S • z) * (z : ℂ) ^ (2 : ℕ) =
      φ₀ z * (z : ℂ) ^ (2 : ℕ) - (12 * Complex.I) / π * (z : ℂ) * φ₂' z -
        36 / (π ^ 2) * φ₄' z :=
  φ₀_S_transform_mul_sq z

/-- **The `E₂` anomaly itself** (package `E2.Transform.E₂_S_transform`):
`E₂` fails to be weight-2 modular by exactly the term `6/(πiz)` — the
single anomaly the split square's `12` and `36` coefficients are built
from (linearly and quadratically). -/
theorem E2_anomaly (z : ℍ) :
    E₂ (ModularGroup.S • z) = z ^ 2 * (E₂ z + 6 / (π * Complex.I * z)) :=
  E₂_S_transform z

/-- **The arithmetic marker**: the split square's cross-term coefficient
`12` is `2·6` (linear order in the anomaly) and the squared-term
coefficient `36` is `6²` (quadratic order) — the same `6` that is `E₂`'s
own anomaly coefficient in `E2_anomaly`. -/
theorem anomaly_coefficients : (12 : ℤ) = 2 * 6 ∧ (36 : ℤ) = 6 ^ 2 := by decide

end

end ClassicalRH.Confluence.SplitSquareDictionary
