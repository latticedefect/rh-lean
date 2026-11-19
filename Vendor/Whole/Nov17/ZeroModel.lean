-- VENDORED from intake/raw/plans_2026-11-17/zero_model/ZeroModel.lean@8e09fae48 (whole file, sealed as it is; source sha256 4c85bfaf98de3f0a4260fdcdcc30e4d139bba995c49639e4a431dfeda09b5718): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The Weil form from the zero side, on the explicit formula for windows.

The explicit formula on windows (`RH.EFBridge`) writes
`W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)² + Σ_{ρ off the line} m_ρ (A_g(ρ)² − B_g(ρ)²)`, where for `ρ = ½ + δ + iγ` the
cosh part is `A_g(ρ) = ∫ g cosh(δt) cos(γt)` and the sinh part is `B_g(ρ) = ∫ g sinh(δt) sin(γt)`, and it bounds
`|B_g(ρ)| ≤ sinh(|δ| a) ∫|g|` for a window of half-width `a`. On that formula:
* the four zeros `ρ, ρ̄, 1 − ρ, 1 − ρ̄` of a quadruple pay the same amount `A² − B²` (`payment_quadruple`);
* under the Riemann hypothesis the form is the sum of squares at the zeros (`weilForm_eq_onLine_of_rh`);
* a negative form names an off-line zero whose sinh part beats its cosh part on that window
  (`exists_offLine_of_weilForm_neg`), and that zero's cosh part is smaller than `sinh(|δ| a) ∫|g|`
  (`exists_offLine_cosh_small_of_weilForm_neg`);
* if at every integer level `n ≥ 4` no off-line zero's sinh part beats its cosh part on a window of zero pole moment,
  the Riemann hypothesis holds (`riemannHypothesis_of_parts`).
-/
import Vendor.Whole.Nov05.EFBridge
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_Hadamard
import Theorems.Thm_RH_RungRoute_xiDivisor_nonneg
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four

namespace RH.ZeroModel

open MeasureTheory RH.Thesis RH.Thesis.Xi RH.EFBridge RH.Thesis.Transfer

/-! ### The quadruple of an off-line zero -/

/-- The cosh part of a window at `ρ̄` equals its cosh part at `ρ`. On the level-certificate route (the zero-side door
`riemannHypothesis_of_parts`). -/
theorem coshPart_conj (g : ℝ → ℝ) (ρ : ℂ) : coshPart g ((starRingEnd ℂ) ρ) = coshPart g ρ := by
  unfold coshPart
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [Real.cos_neg]

/-- The sinh part of a window at `ρ̄` is minus its sinh part at `ρ`. On the level-certificate route (the zero-side
door `riemannHypothesis_of_parts`). -/
theorem sinhPart_conj (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g ((starRingEnd ℂ) ρ) = -sinhPart g ρ := by
  unfold sinhPart
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [Real.sin_neg]

/-- The cosh part of a window at `1 − ρ` equals its cosh part at `ρ`. On the level-certificate route (the zero-side
door `riemannHypothesis_of_parts`). -/
theorem coshPart_one_sub (g : ℝ → ℝ) (ρ : ℂ) : coshPart g (1 - ρ) = coshPart g ρ := by
  unfold coshPart
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 : ((1 - ρ).re - 1 / 2) * t = -((ρ.re - 1 / 2) * t) := by simp; ring
  have h2 : (1 - ρ).im * t = -(ρ.im * t) := by simp
  simp only [h1, h2, Real.cosh_neg, Real.cos_neg]

/-- The sinh part of a window at `1 − ρ` equals its sinh part at `ρ`. On the level-certificate route (the zero-side
door `riemannHypothesis_of_parts`). -/
theorem sinhPart_one_sub (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g (1 - ρ) = sinhPart g ρ := by
  unfold sinhPart
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 : ((1 - ρ).re - 1 / 2) * t = -((ρ.re - 1 / 2) * t) := by simp; ring
  have h2 : (1 - ρ).im * t = -(ρ.im * t) := by simp
  simp only [h1, h2, Real.sinh_neg, Real.sin_neg, neg_mul_neg]

/-- The four zeros of a quadruple pay the same amount: `A_g² − B_g²` takes the same value at `ρ`, `ρ̄`, `1 − ρ` and
`1 − ρ̄`, where `A_g` and `B_g` are the cosh and sinh parts of the window `g`. On the level-certificate route: an
off-line quadruple enters the explicit formula as four equal terms, `4 Re ĝ(ρ)²` in all. -/
theorem payment_quadruple (g : ℝ → ℝ) (ρ : ℂ) :
    coshPart g ((starRingEnd ℂ) ρ) ^ 2 - sinhPart g ((starRingEnd ℂ) ρ) ^ 2 = coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 ∧
    coshPart g (1 - ρ) ^ 2 - sinhPart g (1 - ρ) ^ 2 = coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 ∧
    coshPart g (1 - (starRingEnd ℂ) ρ) ^ 2 - sinhPart g (1 - (starRingEnd ℂ) ρ) ^ 2 =
      coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coshPart_conj, sinhPart_conj]; ring
  · rw [coshPart_one_sub, sinhPart_one_sub]
  · rw [coshPart_one_sub, sinhPart_one_sub, coshPart_conj, sinhPart_conj]; ring

/-! ### The form from the zeros -/

/-- Under Mathlib's `RiemannHypothesis`, for every window `g` of a level `x > 1` the Weil form is the sum over the
zeros of `ξ` of their multiplicity times the square of the window's cosine transform at their height:
`W_x(g) = Σ_ρ m_ρ ĝ(γ)²`. On the level-certificate route: the form from the zero side when every zero is on the line,
from the explicit formula and `offLine_zero_of_rh`. -/
theorem weilForm_eq_onLine_of_rh (hRH : _root_.RiemannHypothesis) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    weilForm x g = ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
      cosTransform g u.val.im ^ 2 := by
  have h := weilForm_eq_onLine_add_offLine hx hg
  rw [offLine_zero_of_rh hRH g, add_zero] at h
  exact h

/-- If on a window `g` of a level `x > 1` no off-line zero of `ξ` has sinh part larger in square than its cosh part,
the Weil form `W_x(g)` is nonnegative. On the level-certificate route (the zero-side door
`riemannHypothesis_of_parts`). Positivity at a level from a condition on the zeros alone. -/
theorem weilForm_nonneg_of_parts {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (h : ∀ u : XiZeros, u.val.re ≠ 1 / 2 → sinhPart g u.val ^ 2 ≤ coshPart g u.val ^ 2) :
    0 ≤ weilForm x g := by
  rw [weilForm_eq_onLine_add_offLine hx hg, offLineSum_eq hg]
  refine add_nonneg (tsum_nonneg fun u => ?_) (tsum_nonneg fun u => ?_)
  · split_ifs
    · exact mul_nonneg (RH.RungRoute.xiDivisor_nonneg u) (sq_nonneg _)
    · simp
  · split_ifs with hu
    · exact le_rfl
    · exact mul_nonneg (RH.RungRoute.xiDivisor_nonneg u) (sub_nonneg.mpr (h u hu))

/-- If `W_x(g) < 0` for a window `g` of a level `x > 1`, some zero `ρ` of `ξ` off the line has `A_g(ρ)² < B_g(ρ)²`:
its sinh part beats its cosh part. On the level-certificate route (the zero-side door `riemannHypothesis_of_parts`). A
level whose form is negative names such a zero. -/
theorem exists_offLine_of_weilForm_neg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hneg : weilForm x g < 0) :
    ∃ u : XiZeros, u.val.re ≠ 1 / 2 ∧ coshPart g u.val ^ 2 < sinhPart g u.val ^ 2 := by
  by_contra hno
  push Not at hno
  exact absurd (weilForm_nonneg_of_parts hx hg hno) (not_le.mpr hneg)

/-- If `W_x(g) < 0` for a window `g` of a level `x > 1`, some off-line zero `ρ = ½ + δ + iγ` of `ξ` has
`|A_g(ρ)| < sinh(|δ| a) ∫|g|`, `a = (log x)/2`, by the bound on the sinh part (`abs_sinhPart_le`). On the
level-certificate route (the zero-side door `riemannHypothesis_of_parts`). A zero close to the line is seen only by a
window whose cosh part nearly vanishes at it. -/
theorem exists_offLine_cosh_small_of_weilForm_neg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hneg : weilForm x g < 0) :
    ∃ u : XiZeros, u.val.re ≠ 1 / 2 ∧
      |coshPart g u.val| < Real.sinh (|u.val.re - 1 / 2| * (Real.log x / 2)) * ∫ t, |g t| := by
  obtain ⟨u, hu, hlt⟩ := exists_offLine_of_weilForm_neg hx hg hneg
  refine ⟨u, hu, lt_of_lt_of_le ?_ (abs_sinhPart_le hg u.val)⟩
  exact sq_lt_sq.mp hlt

/-! ### Positivity at a level -/

/-- If on every window of level `x > 1` with zero pole moment no off-line zero of `ξ` has sinh part larger in square
than its cosh part, then photon-free positivity holds at level `x` (`PFLevel x`). On the level-certificate route (the
zero-side door `riemannHypothesis_of_parts`). The level statement from the zero side. -/
theorem pfLevel_of_parts {x : ℝ} (hx : 1 < x)
    (h : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      ∀ u : XiZeros, u.val.re ≠ 1 / 2 → sinhPart g u.val ^ 2 ≤ coshPart g u.val ^ 2) :
    PFLevel x :=
  fun g hg hM => weilForm_nonneg_of_parts hx hg (h g hg hM)

/-- The zero-side door: if at every integer level `n ≥ 4`, on every window of level `n` with zero pole moment, no
off-line zero of `ξ` has sinh part larger in square than its cosh part, then Mathlib's `RiemannHypothesis` holds,
through `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four`. On the level-certificate route: the levels
`n ≥ 4` from a condition on the zeros. -/
theorem riemannHypothesis_of_parts
    (h : ∀ n : ℕ, 4 ≤ n → ∀ g : ℝ → ℝ, IsWindow (n : ℝ) g → poleMoment g = 0 →
      ∀ u : XiZeros, u.val.re ≠ 1 / 2 → sinhPart g u.val ^ 2 ≤ coshPart g u.val ^ 2) :
    _root_.RiemannHypothesis :=
  RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn =>
    pfLevel_of_parts (by exact_mod_cast (show 1 < n by omega)) (h n hn)

end RH.ZeroModel

#print axioms RH.ZeroModel.coshPart_conj
#print axioms RH.ZeroModel.sinhPart_conj
#print axioms RH.ZeroModel.coshPart_one_sub
#print axioms RH.ZeroModel.sinhPart_one_sub
#print axioms RH.ZeroModel.payment_quadruple
#print axioms RH.ZeroModel.weilForm_eq_onLine_of_rh
#print axioms RH.ZeroModel.weilForm_nonneg_of_parts
#print axioms RH.ZeroModel.exists_offLine_of_weilForm_neg
#print axioms RH.ZeroModel.exists_offLine_cosh_small_of_weilForm_neg
#print axioms RH.ZeroModel.pfLevel_of_parts
#print axioms RH.ZeroModel.riemannHypothesis_of_parts
