/-
The zero-side model of `NOTES.md`, on the sealed explicit formula.

The record has the explicit formula on windows, sealed in `Vendor/Whole/Nov05/EFBridge.lean`:
`W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)² + Σ_{ρ off the line} m_ρ (A_g(ρ)² − B_g(ρ)²)`, each zero's payment `A² − B²`, the
bound `|B_g(ρ)| ≤ sinh(|δ| a) ∫|g|`, and (in `Vendor/Whole/Nov15/PhotonFreeDoor.lean`) that an off-line zero gives a
window of some level with negative form. What the model's runs (E1, E2, E3) add is stated here on those:
* the four zeros of a quadruple pay the same amount (the model's `4 Re ĝ(z)²`);
* under RH the form is the sum of squares at the zeros (E1);
* a negative form at a level names an off-line zero whose sinh part beats its cosh part on that window (E2), and that
  zero's distance from the line is bounded below by the window (the dependence on `δ` in E3);
* if RH fails there is one threshold level: positivity holds at every level below it and fails at every level above
  (the single sign change of E2 and E3), and the threshold is at least `7/2`.
The level at which a given off-line zero is first seen (E3's table) is not proved here.
-/
import Vendor.Whole.Nov05.EFBridge
import Vendor.Whole.Nov15.PhotonFreeDoor
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Hadamard
import Theorems.Thm_RH_RungRoute_xiDivisor_nonneg
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_LevelThree_Band_Wire_pfLevel_of_le_seven_halves
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four

namespace RH.ZeroModel

open MeasureTheory RH.Thesis RH.Thesis.Xi RH.EFBridge RH.Thesis.Transfer

/-! ### The quadruple of an off-line zero -/

/-- The cosh part of a window at `ρ̄` is its cosh part at `ρ`. -/
theorem coshPart_conj (g : ℝ → ℝ) (ρ : ℂ) : coshPart g ((starRingEnd ℂ) ρ) = coshPart g ρ := by
  unfold coshPart
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [Real.cos_neg]

/-- The sinh part of a window at `ρ̄` is minus its sinh part at `ρ`. -/
theorem sinhPart_conj (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g ((starRingEnd ℂ) ρ) = -sinhPart g ρ := by
  unfold sinhPart
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [Real.sin_neg]

/-- The cosh part of a window at `1 − ρ` is its cosh part at `ρ`. -/
theorem coshPart_one_sub (g : ℝ → ℝ) (ρ : ℂ) : coshPart g (1 - ρ) = coshPart g ρ := by
  unfold coshPart
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 : ((1 - ρ).re - 1 / 2) * t = -((ρ.re - 1 / 2) * t) := by simp; ring
  have h2 : (1 - ρ).im * t = -(ρ.im * t) := by simp
  simp only [h1, h2, Real.cosh_neg, Real.cos_neg]

/-- The sinh part of a window at `1 − ρ` is its sinh part at `ρ`. -/
theorem sinhPart_one_sub (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g (1 - ρ) = sinhPart g ρ := by
  unfold sinhPart
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h1 : ((1 - ρ).re - 1 / 2) * t = -((ρ.re - 1 / 2) * t) := by simp; ring
  have h2 : (1 - ρ).im * t = -(ρ.im * t) := by simp
  simp only [h1, h2, Real.sinh_neg, Real.sin_neg, neg_mul_neg]

/-- **The four zeros of a quadruple pay the same amount**: `A² − B²` takes the same value at `ρ`, `ρ̄`, `1 − ρ` and
`1 − ρ̄`. On the route: the model's off-line term `4 Re ĝ(z)²` is four equal terms of the sealed explicit formula. -/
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

/-- **Under RH the Weil form of a window is the sum of squares of its transform at the zeros**:
`W_x(g) = Σ_ρ m_ρ ĝ(γ)²`. On the route: the identity run E1 checks against the zeros stored by LMFDB; from the sealed
explicit formula and `offLine_zero_of_rh`. -/
theorem weilForm_eq_onLine_of_rh (hRH : _root_.RiemannHypothesis) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ}
    (hg : IsWindow x g) :
    weilForm x g = ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
      cosTransform g u.val.im ^ 2 := by
  have h := weilForm_eq_onLine_add_offLine hx hg
  rw [offLine_zero_of_rh hRH g, add_zero] at h
  exact h

/-- **A window on which no off-line zero's sinh part beats its cosh part has non-negative Weil form.** On the route:
positivity at a level from a condition on the zeros alone; from the sealed explicit formula in real form. -/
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

/-- **A negative Weil form names an off-line zero**: if `W_x(g) < 0` for a window `g`, some zero `ρ` of `ξ` off the
line has `A_g(ρ)² < B_g(ρ)²`. On the route: what a level "sees" in runs E2 and E3 is such a zero. -/
theorem exists_offLine_of_weilForm_neg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hneg : weilForm x g < 0) :
    ∃ u : XiZeros, u.val.re ≠ 1 / 2 ∧ coshPart g u.val ^ 2 < sinhPart g u.val ^ 2 := by
  by_contra hno
  push Not at hno
  exact absurd (weilForm_nonneg_of_parts hx hg hno) (not_le.mpr hneg)

/-- **The zero a negative form names is at a distance the window bounds below**: if `W_x(g) < 0`, some off-line zero
`ρ = ½ + δ + iγ` has `|A_g(ρ)| < sinh(|δ| a) ∫|g|`, `a = (log x)/2`. On the route: the dependence on the distance `δ` in
run E3; a zero close to the line is seen only by a window whose cosh part nearly vanishes at it. From the sealed
`abs_sinhPart_le`. -/
theorem exists_offLine_cosh_small_of_weilForm_neg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hneg : weilForm x g < 0) :
    ∃ u : XiZeros, u.val.re ≠ 1 / 2 ∧
      |coshPart g u.val| < Real.sinh (|u.val.re - 1 / 2| * (Real.log x / 2)) * ∫ t, |g t| := by
  obtain ⟨u, hu, hlt⟩ := exists_offLine_of_weilForm_neg hx hg hneg
  refine ⟨u, hu, lt_of_lt_of_le ?_ (abs_sinhPart_le hg u.val)⟩
  exact sq_lt_sq.mp hlt

/-! ### Positivity at a level, and the threshold -/

/-- **Positivity at level `x` from the zeros**: if on every window of level `x` with zero pole moment no off-line
zero's sinh part beats its cosh part, then `PFLevel x`. On the route: the level statement of the live path, from the
zero side. -/
theorem pfLevel_of_parts {x : ℝ} (hx : 1 < x)
    (h : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      ∀ u : XiZeros, u.val.re ≠ 1 / 2 → sinhPart g u.val ^ 2 ≤ coshPart g u.val ^ 2) :
    PFLevel x :=
  fun g hg hM => weilForm_nonneg_of_parts hx hg (h g hg hM)

/-- **Door: RH from the parts of the off-line zeros at the integer levels.** If at every integer level `n ≥ 4`, on
every window with zero pole moment, no off-line zero's sinh part beats its cosh part, then Mathlib's
`RiemannHypothesis`. On the sealed `riemannHypothesis_of_pfLevel_ge_four`. -/
theorem riemannHypothesis_of_parts
    (h : ∀ n : ℕ, 4 ≤ n → ∀ g : ℝ → ℝ, IsWindow (n : ℝ) g → poleMoment g = 0 →
      ∀ u : XiZeros, u.val.re ≠ 1 / 2 → sinhPart g u.val ^ 2 ≤ coshPart g u.val ^ 2) :
    _root_.RiemannHypothesis :=
  RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn =>
    pfLevel_of_parts (by exact_mod_cast (show 1 < n by omega)) (h n hn)

/-- **If RH fails there is one threshold level.** There is `x₀ ≥ 7/2` with `PFLevel x` at every level `1 < x < x₀` and
`¬ PFLevel x` at every level `x > x₀`. On the route: the single sign change of runs E2 and E3 as a statement about `ζ`;
from the sealed `riemannHypothesis_of_photonFreePos`, `pfLevel_mono` and `pfLevel_of_le_seven_halves`. -/
theorem exists_threshold_of_not_rh (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ x₀ : ℝ, 7 / 2 ≤ x₀ ∧ (∀ x, 1 < x → x < x₀ → PFLevel x) ∧ (∀ x, x₀ < x → ¬ PFLevel x) := by
  set S : Set ℝ := {x | 1 < x ∧ ¬ PFLevel x} with hS
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hRH (RH.OneSided.riemannHypothesis_of_photonFreePos fun x hx g hg hM => ?_)
    have hx' : x ∉ S := by rw [hemp]; exact Set.notMem_empty x
    have hpf : PFLevel x := by
      by_contra hc
      exact hx' ⟨hx, hc⟩
    exact hpf g hg hM
  have hbdd : BddBelow S := ⟨1, fun x hx => hx.1.le⟩
  have hlow : ∀ x ∈ S, 7 / 2 < x := by
    intro x hx
    by_contra hle
    exact hx.2 (RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves hx.1 (not_lt.mp hle))
  refine ⟨sInf S, le_csInf hne fun x hx => (hlow x hx).le, fun x hx hlt => ?_, fun x hx hpf => ?_⟩
  · by_contra hc
    exact absurd (csInf_le hbdd (show x ∈ S from ⟨hx, hc⟩)) (not_le.mpr hlt)
  · obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
    exact hs.2 (pfLevel_mono hs.1 hsx.le hpf)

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
#print axioms RH.ZeroModel.exists_threshold_of_not_rh
