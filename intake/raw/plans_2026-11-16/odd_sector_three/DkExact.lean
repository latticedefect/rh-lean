-- rh-lean's own (2026-11-16). Builds on the intake modules `ThreeForm` (this folder), `Bounds`
-- (`plans_2026-11-12/door_h3_level_two/`, with `ArchLevy`'s `levyW_hasSum`) and the sealed `hasSum_termK`.
-- Compile with `test.sh`. Intake only: not built, not in the DAG.
import ThreeForm
import Bounds
import Theorems.Thm_RH_Thesis_CC_hasSum_termK

/-!
# The diagonal entries of the door's form, exactly

The `k`-th diagonal entry of the door's form in the Fourier basis of period `2L` (`form_two_ge`, `form_three_ge`) has the
archimedean part `c_L + W_k/2`. With the Lévy weight's series `w(y) = 2 Σ_m e^{−a_m y}`, `a_m = 2m + ½` (`levyW_hasSum`), each
term integrates in closed form (`integral_exp_one_sub_cos`), and its leading part is the `m`-th term of the archimedean kernel's
series (`hasSum_termK`). So, with `ω = πk/L`,

    c_L + W_k/2 − k(ω)/2 = Σ_m (−1)^k e^{−a_m L} a_m / (a_m² + ω²)          (`diag_exact`),

a series in `e^{−2L}`: the entry is half the archimedean kernel at the mode's frequency plus a fast boundary correction.
-/

set_option autoImplicit false
noncomputable section

namespace RH.OddThree

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad RH.DoorH3

/-- `a_m = 2m + ½`, the exponents of `w(y) = 2 Σ_m e^{−a_m y}`. -/
def aE (m : ℕ) : ℝ := 2 * (m : ℝ) + 1 / 2

lemma aE_pos (m : ℕ) : 0 < aE m := by unfold aE; positivity

/-- `∫₀ᴸ e^{−ay}(1 − cos ωy) dy = (1 − e^{−aL})/a − a(1 − σ e^{−aL})/(a² + ω²)` when `sin ωL = 0`, `cos ωL = σ`. -/
lemma integral_exp_one_sub_cos {a ω L σ : ℝ} (ha : 0 < a) (hs : Real.sin (ω * L) = 0) (hc : Real.cos (ω * L) = σ) :
    ∫ y in (0:ℝ)..L, Real.exp (-a * y) * (1 - Real.cos (ω * y))
      = (1 - Real.exp (-a * L)) / a - a * (1 - σ * Real.exp (-a * L)) / (a ^ 2 + ω ^ 2) := by
  have ha' : a ≠ 0 := ha.ne'
  have hd : a ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hder : ∀ y ∈ Set.uIcc (0:ℝ) L, HasDerivAt
      (fun y => -(Real.exp (-a * y) / a)
        - Real.exp (-a * y) * (-a * Real.cos (ω * y) + ω * Real.sin (ω * y)) / (a ^ 2 + ω ^ 2))
      (Real.exp (-a * y) * (1 - Real.cos (ω * y))) y := by
    intro y _
    have h1 := ((hasDerivAt_id' y).const_mul (-a)).exp
    have hc' := ((hasDerivAt_id' y).const_mul ω).cos
    have hs' := ((hasDerivAt_id' y).const_mul ω).sin
    have := ((h1.div_const a).neg).sub
      ((h1.mul ((hc'.const_mul (-a)).add (hs'.const_mul ω))).div_const (a ^ 2 + ω ^ 2))
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun y => Real.exp (-a * y) * (1 - Real.cos (ω * y))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, hs, hc]
  field_simp
  ring

/-- The Lévy energy against `1 − cos ωy` is the sum of its terms in `w = 2 Σ e^{−a_m y}`. -/
theorem hasSum_levy_terms {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    HasSum (fun m : ℕ => ∫ y in (0:ℝ)..L, 2 * Real.exp (-aE m * y) * (1 - Real.cos (ω * y)))
      (∫ y in (0:ℝ)..L, levyW y * (1 - Real.cos (ω * y))) := by
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := L)
    (F := fun (m : ℕ) y => 2 * Real.exp (-aE m * y) * (1 - Real.cos (ω * y)))
    (f := fun y => levyW y * (1 - Real.cos (ω * y)))
    (fun m y => 2 * Real.exp (-aE m * y) * (1 - Real.cos (ω * y)))
    (fun m => (by fun_prop : Continuous fun y : ℝ =>
      2 * Real.exp (-aE m * y) * (1 - Real.cos (ω * y))).aestronglyMeasurable)
    (fun m => by
      filter_upwards with y _
      exact (Real.norm_of_nonneg (by have := one_sub_cos_nonneg (ω * y); positivity)).le)
    (by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hL.le] at hy
      exact ((levyW_hasSum hy.1).mul_right (1 - Real.cos (ω * y))).summable)
    (by
      refine (intervalIntegrable_levyW_one_sub_cos hL ω).congr fun y hy => ?_
      rw [Set.uIoc_of_le hL.le] at hy
      exact (((levyW_hasSum hy.1).mul_right (1 - Real.cos (ω * y))).tsum_eq).symm)
    (by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hL.le] at hy
      exact (levyW_hasSum hy.1).mul_right _)
  exact H

/-- **The Lévy energy of the `k`-th mode as a series.** With `ω = πk/L` and `σ = (−1)^k`,
`W_k = Σ_m (termK m ω − 2e^{−a_m L}(1/a_m − σ a_m/(a_m² + ω²)))`. -/
theorem hasSum_levyCos {L : ℝ} (hL : 0 < L) (k : ℤ) :
    HasSum (fun m : ℕ => RH.Thesis.CC.termK m (Real.pi * k / L)
        - 2 * Real.exp (-aE m * L) * (1 / aE m - (-1 : ℝ) ^ k * aE m / (aE m ^ 2 + (Real.pi * k / L) ^ 2)))
      (levyCos L k) := by
  set ω := Real.pi * k / L with hωdef
  have hωL : ω * L = (k : ℝ) * Real.pi := by rw [hωdef]; field_simp
  have hs : Real.sin (ω * L) = 0 := by rw [hωL, Real.sin_int_mul_pi]
  have hc : Real.cos (ω * L) = (-1 : ℝ) ^ k := by rw [hωL, Real.cos_int_mul_pi]
  have hlev : levyCos L k = ∫ y in (0:ℝ)..L, levyW y * (1 - Real.cos (ω * y)) := by
    unfold levyCos
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hωdef]
    ring_nf
  rw [hlev]
  convert hasSum_levy_terms hL ω using 1
  funext m
  have ha := aE_pos m
  have hint : ∫ y in (0:ℝ)..L, 2 * Real.exp (-aE m * y) * (1 - Real.cos (ω * y))
      = 2 * ∫ y in (0:ℝ)..L, Real.exp (-aE m * y) * (1 - Real.cos (ω * y)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  rw [hint, integral_exp_one_sub_cos ha hs hc]
  symm
  unfold RH.Thesis.CC.termK
  have hA : ((m : ℝ) + 1 / 4) ≠ 0 := by positivity
  have hA2 : ((m : ℝ) + 1 / 4) ^ 2 + (ω / 2) ^ 2 ≠ 0 := by positivity
  have ha' : aE m ≠ 0 := ha.ne'
  have hd : aE m ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have haE : aE m = 2 * ((m : ℝ) + 1 / 4) := by unfold aE; ring
  rw [haE] at ha' hd ⊢
  field_simp
  ring

/-- `∫_L^∞ w = Σ_m 2e^{−a_m L}/a_m`. -/
theorem hasSum_levyW_Ioi {L : ℝ} (hL : 0 < L) :
    HasSum (fun m : ℕ => 2 * Real.exp (-aE m * L) / aE m) (∫ u in Set.Ioi L, levyW u) := by
  have hint : ∀ m : ℕ, Integrable (fun u => 2 * Real.exp (-aE m * u)) (volume.restrict (Set.Ioi L)) :=
    fun m => (exp_neg_integrableOn_Ioi L (aE_pos m)).const_mul 2
  have hval : ∀ m : ℕ, ∫ u in Set.Ioi L, 2 * Real.exp (-aE m * u) = 2 * Real.exp (-aE m * L) / aE m := by
    intro m
    have ha := aE_pos m
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) L]
    field_simp
  have hw := (levyW_hasSum hL).summable
  have hsum : Summable fun m : ℕ => 2 * Real.exp (-aE m * L) / aE m := by
    refine Summable.of_nonneg_of_le (fun m => by have := aE_pos m; positivity) (fun m => ?_) (hw.mul_left 2)
    have ha : 1 / 2 ≤ aE m := by unfold aE; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have he : 0 < 2 * Real.exp (-aE m * L) := by positivity
    rw [div_le_iff₀ (aE_pos m)]
    show 2 * Real.exp (-aE m * L) ≤ 2 * (2 * Real.exp (-(2 * (m : ℝ) + 1 / 2) * L)) * aE m
    have : -aE m * L = -(2 * (m : ℝ) + 1 / 2) * L := by unfold aE; ring
    rw [← this]
    nlinarith
  have hnorm : Summable fun m : ℕ => ∫ u in Set.Ioi L, ‖2 * Real.exp (-aE m * u)‖ := by
    refine hsum.congr fun m => ?_
    rw [← hval m]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have H := integral_tsum_of_summable_integral_norm hint hnorm
  have hae : ∫ u in Set.Ioi L, ∑' m : ℕ, 2 * Real.exp (-aE m * u) = ∫ u in Set.Ioi L, levyW u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    exact (levyW_hasSum (lt_trans hL hu)).tsum_eq
  rw [hae] at H
  simp_rw [hval] at H
  rw [← H]
  exact hsum.hasSum

/-- **The diagonal entry, exactly.** For `L > 0`, `k ∈ ℤ`, `ω = πk/L`:
`c_L + W_k/2 − k(ω)/2 = Σ_m (−1)^k e^{−a_m L} a_m/(a_m² + ω²)`. On the path: the odd sector at level 3 needs the diagonal to
`10⁻⁷`; this reduces it to the archimedean kernel at `ω` and a series in `e^{−2L}`. -/
theorem diag_exact {L : ℝ} (hL : 0 < L) (k : ℤ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ k * Real.exp (-aE m * L) * aE m / (aE m ^ 2 + (Real.pi * k / L) ^ 2))
      (cArch L + levyCos L k / 2 - RH.Thesis.archKernel (Real.pi * k / L) / 2) := by
  have h1 := hasSum_levyCos hL k
  have h2 := RH.Thesis.CC.hasSum_termK (Real.pi * k / L)
  have h3 := hasSum_levyW_Ioi hL
  have h4 := (h3.sub (h2.sub h1)).div_const 2
  have hf : (fun m : ℕ => (-1 : ℝ) ^ k * Real.exp (-aE m * L) * aE m / (aE m ^ 2 + (Real.pi * k / L) ^ 2))
      = fun m : ℕ => (2 * Real.exp (-aE m * L) / aE m - (RH.Thesis.CC.termK m (Real.pi * k / L)
          - (RH.Thesis.CC.termK m (Real.pi * k / L) - 2 * Real.exp (-aE m * L) * (1 / aE m
            - (-1 : ℝ) ^ k * aE m / (aE m ^ 2 + (Real.pi * k / L) ^ 2))))) / 2 := by
    funext m
    have ha := (aE_pos m).ne'
    have hd : aE m ^ 2 + (Real.pi * k / L) ^ 2 ≠ 0 := by have := aE_pos m; positivity
    field_simp
    ring
  have hv : cArch L + levyCos L k / 2 - RH.Thesis.archKernel (Real.pi * k / L) / 2
      = ((∫ u in Set.Ioi L, levyW u) - (RH.Thesis.archKernel (Real.pi * k / L) - RH.Thesis.archKernel 0
          - levyCos L k)) / 2 := by
    unfold cArch
    ring
  rw [hf, hv]
  exact h4

end RH.OddThree

#print axioms RH.OddThree.integral_exp_one_sub_cos
#print axioms RH.OddThree.hasSum_levyCos
#print axioms RH.OddThree.hasSum_levyW_Ioi
#print axioms RH.OddThree.diag_exact
