import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The statements that are NOT proved (each ends in an explicit `sorry`)

Everything proved is in `Main.lean`.  This file only records, on the frozen definitions of
`Definitions.Def_RH_Thesis_WeilForm`, the targets that remain open.  Not built.
-/

open RH.Thesis MeasureTheory Real Set

namespace RH.Thesis.CC.Open

/-- **Connes–Consani, Theorem 1, translated** (see `DICTIONARY.md`).  Their `W_∞(g*g*) ≥ Tr(ϑ(g) S ϑ(g)*) ≥ 0`
for `g` supported in `[2^{-1/2}, 2^{1/2}]` with `ĝ(i/2) = ĝ(0) = 0` is, on our definitions, positivity of
`weilForm` at levels `x ≤ 2` on the codimension-one subspace `∫ g = 0` of the photon-free windows.
BLOCKED: needs the whole of CC sections 4-6 (Sonin trace identity, prolate expansion of `ε`, and the
numerical Toeplitz spectral estimate of `K`); the HTML copy of the paper I could read stops inside section 5. -/
theorem cc_theorem1_translated : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment g = 0 → (∫ w, g w) = 0 → 0 ≤ weilForm x g := by
  sorry

/-- **The missing interval**: photon-free positivity at every level `1 < x < 2` (no `∫ g = 0`).
Proved for `x ≤ 7/5` in `Main.lean` (`photonFree_le_seven_fifths`); open above. -/
theorem photonFree_lt_two : ∀ x : ℝ, 1 < x → x < 2 → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment g = 0 → 0 ≤ weilForm x g := by
  sorry

/-- Rounded-up band constants `λ₀(½ log(17/10) · j) + 10⁻³`, `j = 1..12` (top eigenvalue of the
time-band limiting operator, computed in floating point; NOT verified rigorously). -/
noncomputable def θ2 : ℕ → ℝ
  | 1 => 0.169 | 2 => 0.329 | 3 => 0.475 | 4 => 0.602 | 5 => 0.707 | 6 => 0.791
  | 7 => 0.855 | 8 => 0.902 | 9 => 0.935 | 10 => 0.958 | 11 => 0.974 | 12 => 0.984
  | _ => 1

/-- **Band concentration (time-band limiting)**: a window of level `17/10` carries at most the fraction
`θ2 j` of its Fourier mass `π ∫ h²` in `0 < τ ≤ j`.  This is the single analytic input that
`Main.lean`'s `photonFree_le_1_7_of_band` consumes (it proves photon-free positivity on `(1, 17/10]`
from it).  Equivalent to upper bounds on the top eigenvalue `λ₀(c)` of the sinc kernel on `[-1,1]`
at `c = ½ log(17/10) · j`: `λ₀ ≈ 0.168, 0.328, 0.473, 0.600, 0.705, 0.789, 0.853, 0.900, 0.934, 0.957,
0.972, 0.982` (floating point).  BLOCKED: no rigorous upper bound for a prolate eigenvalue is in
Mathlib or in the repository; the crude (trace) bound `λ₀ ≤ 2c/π` is what `Main.lean` uses for `x ≤ 7/5`. -/
def BandHyp : Prop :=
  ∀ h : ℝ → ℝ, IsWindow (17 / 10) h → ∀ j : ℕ, 1 ≤ j → j ≤ 12 →
    ∫ τ in Ioc (0 : ℝ) (j : ℝ), cosTransform h τ ^ 2 ≤ θ2 j * (π * ∫ w, h w ^ 2)

theorem band_concentration : BandHyp := by
  sorry

end RH.Thesis.CC.Open
