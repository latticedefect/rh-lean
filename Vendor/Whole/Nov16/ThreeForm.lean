-- VENDORED from intake/raw/plans_2026-11-16/odd_sector_three/ThreeForm.lean@77ded3b0a (whole file, sealed as it is; source sha256 a7d60f8612d7a433f8a2fe6f31f03dcbbde316857df10ba50fd467fd84c8a8e2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). Builds on the intake modules `LevelTwoForm` (`plans_2026-11-12/door_h3_level_two/`) and `Prop41`.
-- Compile with `test.sh`. Intake only: not built, not in the DAG.
import Definitions.Def_U63_LevelTwoForm
import Vendor.Nov12.LevelTwoForm
import Theorems.Thm_RH_DoorH3_phiV_end
import Theorems.Thm_RH_DoorH3_form_two
import Theorems.Thm_RH_DoorH3_intervalIntegrable_of_bound
import Theorems.Thm_RH_DoorH3_one_sub_cos_nonneg
import Theorems.Thm_RH_DoorH3_intervalIntegrable_levyW_one_sub_cos
import Theorems.Thm_RH_DoorH3_intervalIntegrable_levyW_phiV
import Theorems.Thm_RH_DoorH3_hasSum_phiV_sub
import Theorems.Thm_RH_DoorH3_coef_summable
import Theorems.Thm_RH_DoorH3_summable_coef_mul
import Theorems.Thm_RH_DoorH3_levy_ge
import Theorems.Thm_RH_DoorH3_hasSum_pole
import Theorems.Thm_RH_DoorH3_form_two_ge
import Definitions.Def_U63_Fourier
import Vendor.Nov12.Fourier
import Theorems.Thm_RH_DoorH3_hasSum_of_eq
import Theorems.Thm_RH_DoorH3_hasSum_conj_mul_fourierCoeffOn
import Theorems.Thm_RH_DoorH3_intervalIntegral_eq_integral_of_supp
import Theorems.Thm_RH_DoorH3_memLp_Ioc_of_bound
import Theorems.Thm_RH_DoorH3_fourierCoeffOn_shift
import Theorems.Thm_RH_DoorH3_hasSum_convStar_self
import Theorems.Thm_RH_DoorH3_coef_nonneg
import Theorems.Thm_RH_DoorH3_fV_supp
import Theorems.Thm_RH_DoorH3_fV_measurable
import Theorems.Thm_RH_DoorH3_fV_bound
import Theorems.Thm_RH_DoorH3_hasSum_phiV
import Theorems.Thm_RH_DoorH3_hasSum_coef
import Definitions.Def_U63_ConnesQuadProp41
import Vendor.Nov08.ConnesQuadProp41
import Theorems.Thm_RH_ConnesVSQuad_star_mul_exp
import Theorems.Thm_RH_ConnesVSQuad_integrand_pos
import Theorems.Thm_RH_ConnesVSQuad_integrand_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_pos
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_off
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_diag
import Theorems.Thm_RH_ConnesVSQuad_exp_arg
import Theorems.Thm_RH_ConnesVSQuad_qPt_off
import Theorems.Thm_RH_ConnesVSQuad_qPt_diag
import Theorems.Thm_RH_ConnesVSQuad_qPt_re
import Theorems.Thm_RH_ConnesVSQuad_psiDirac_int
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiDirac
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDirac_int
import Theorems.Thm_RH_ConnesVSQuad_psiDirac_neg
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDirac_neg
import Theorems.Thm_RH_ConnesVSQuad_qPt_off_psi
import Theorems.Thm_RH_ConnesVSQuad_qPt_diag_psi
import Theorems.Thm_RH_ConnesVSQuad_qPt_zero
import Theorems.Thm_RH_ConnesVSQuad_specialQ_add
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDiracComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_dirac
import Theorems.Thm_RH_ConnesVSQuad_psiDensity_eq
import Theorems.Thm_RH_ConnesVSQuad_continuous_psiDirac_left
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_psiDirac_mul
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiDensity
import Theorems.Thm_RH_ConnesVSQuad_specialQ_density
import Theorems.Thm_RH_ConnesVSQuad_specialQ_continuousOn
import Theorems.Thm_RH_ConnesVSQuad_specialQ_pole
import Theorems.Thm_RH_ConnesVSQuad_specialQ_primeComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_pole_primeComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_smul
import Theorems.Thm_RH_ConnesVSQuad_specialQ_congr
import Theorems.Thm_RH_ConnesVSQuad_specialQ_delta
import Theorems.Thm_RH_ConnesVSQuad_aestronglyMeasurable_of_mul
import Theorems.Thm_RH_ConnesVSQuad_abs_psiDirac_sub_le
import Theorems.Thm_RH_ConnesVSQuad_abs_derivPsi_sub_le
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FP
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiFP
import Theorems.Thm_RH_ConnesVSQuad_specialQ_FP
import Theorems.Thm_RH_ConnesVSQuad_abs_mul_levyW_le
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_mul_levyW
import Theorems.Thm_RH_ConnesVSQuad_specialQ_arch
import Theorems.Thm_RH_ConnesVSQuad_specialQ_weilKernel
import Theorems.Thm_RH_ConnesVSQuad_dotProduct_trunc
import Theorems.Thm_RH_ConnesVSQuad_qForm_add
import Theorems.Thm_RH_ConnesVSQuad_phiV_zero
import Theorems.Thm_RH_ConnesVSQuad_integrable_Ub_pos
import Theorems.Thm_RH_ConnesVSQuad_integrable_Ub_neg
import Theorems.Thm_RH_ConnesVSQuad_star_fV_mul
import Theorems.Thm_RH_ConnesVSQuad_convStar_fV
import Theorems.Thm_RH_ConnesVSQuad_phiV_eq
import Theorems.Thm_RH_ConnesVSQuad_norm_convStar_le
import Theorems.Thm_RH_ConnesVSQuad_convStar_self_zero
import Theorems.Thm_RH_ConnesVSQuad_integrable_normSq_fV
import Theorems.Thm_RH_ConnesVSQuad_abs_phiV_le
import Theorems.Thm_RH_ConnesVSQuad_qPt_re_kC
import Theorems.Thm_RH_ConnesVSQuad_continuous_kC
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_fun_sum
import Theorems.Thm_RH_ConnesVSQuad_integral_sum_sum
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_density_qPt
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FPd
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FP_qPt
import Theorems.Thm_RH_ConnesVSQuad_qForm_qDirac
import Theorems.Thm_RH_ConnesVSQuad_qForm_qDensity
import Theorems.Thm_RH_ConnesVSQuad_qForm_qArch
import Theorems.Thm_RH_ConnesVSQuad_levyW_nonneg'
import Theorems.Thm_RH_ConnesVSQuad_archPair_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_integral_pole
import Theorems.Thm_RH_ConnesVSQuad_pole_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_primes_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_differentiableAt_psiArch
import Theorems.Thm_RH_ConnesVSQuad_differentiableAt_psiDiracComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_qWeil
import Theorems.Thm_RH_ConnesVSQuad_qWeil_lower
import Theorems.Thm_RH_ConnesVSQuad_rayleigh_nonempty
import Theorems.Thm_RH_ConnesVSQuad_rayleigh_lower
import Theorems.Thm_RH_ConnesVSQuad_lamWeil_le_lamStar
import Theorems.Thm_RH_ConnesVSQuad_H1_weil
import Theorems.Thm_RH_ConnesVSQuad_theorem_6_1_weil

/-!
# The door's form at level 3 is diagonal in the Fourier basis of period `2 log 3`

At `x = 3` the prime comb of `qWeil 3` reads `Φ` at `log 2` and `log 3`; `Φ(log 3) = 0` (the window is `[0, log 3]`), so
`v·Q_N v = archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ − (log 2/√2) Φ(log 2)`, `L = log 3` (`form_three`). With `Φ` the cosine series of
`hasSum_phiV`, the prime 2 adds `−(log 2/√2) cos(πk log 2/L)` to the `k`-th diagonal entry, and lower bounds `c₀ ≤ c_L`,
`ω_k ≤ W_k`, `π_k ≤ p_k`, `ρ_k ≤ −(log 2/√2) cos(πk log 2/L)` give `4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k + ρ_k) ≤ v·Q_N v`
(`form_three_ge`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.OddThree

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad RH.DoorH3 Matrix
open scoped ArithmeticFunction

/-- **The form at level 3.** `v·Q_N v = archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ − (log 2/√2) Φ(log 2)`, `L = log 3`, `Φ = phiV L v`.
On the path: the door's form at level 3, where the prime 2 is the only prime read. -/
theorem form_three (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qWeil 3) N *ᵥ v =
      archPair (Real.log 3) (phiV (Real.log 3) v)
        + (∫ y in (0:ℝ)..Real.log 3, 2 * Real.cosh (y / 2) * phiV (Real.log 3) v y)
        - Real.log 2 / Real.sqrt 2 * phiV (Real.log 3) v (Real.log 2) := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hD : IntervalIntegrable (fun y : ℝ => 2 * Real.cosh (y / 2)) volume 0 (Real.log 3) :=
    (by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 _
  have hsplit : qForm (qWeil 3) v = qForm (qArch (Real.log 3)) v +
      (qForm (qDensity (Real.log 3) (fun y => 2 * Real.cosh (y / 2))) v +
        qForm (qDirac (Real.log 3) (Finset.Icc 1 ⌊(3:ℝ)⌋₊) (fun k => -(Λ k / Real.sqrt k))
          (fun k => Real.log k)) v) := by
    rw [← qForm_add, ← qForm_add]
    rfl
  rw [dotProduct_trunc, hsplit, qForm_qArch hL, qForm_qDensity hL hD, qForm_qDirac]
  have hfl : ⌊(3:ℝ)⌋₊ = 3 := by norm_num
  have hp : ∑ k ∈ Finset.Icc 1 ⌊(3:ℝ)⌋₊, -(Λ k / Real.sqrt k) * phiV (Real.log 3) v (Real.log k)
      = -(Real.log 2 / Real.sqrt 2) * phiV (Real.log 3) v (Real.log 2) := by
    rw [hfl]
    have : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
    simp only [ArithmeticFunction.vonMangoldt_apply_one, zero_div, neg_zero, zero_mul, zero_add]
    rw [show ((3:ℕ) : ℝ) = 3 by norm_num, phiV_end hL, mul_zero, add_zero,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast
    ring
  rw [hp, neg_mul, ← sub_eq_add_neg, ← add_sub_assoc]

/-- **The form at level 3 is bounded below by a diagonal form.** For `c₀ ≤ c_L` and bounded `ω_k ≤ W_k`, `π_k ≤ p_k`,
`ρ_k ≤ −(log 2/√2) cos(πk log 2/L)` (`L = log 3`), `4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k + ρ_k) ≤ v·Q_N v`. On the path: the odd
sector bound at level 3 reduces to weighted sums of the nonnegative `‖f̂_k‖²`. -/
theorem form_three_ge {N : ℕ} (v : Idx N → ℝ) (c₀ : ℝ) (hc : c₀ ≤ cArch (Real.log 3)) (ω π ρ : ℤ → ℝ) {B : ℝ}
    (hωB : ∀ k, |ω k| ≤ B) (hπB : ∀ k, |π k| ≤ B) (hρB : ∀ k, |ρ k| ≤ B)
    (hω : ∀ k, ω k ≤ levyCos (Real.log 3) k) (hπ : ∀ k, π k ≤ poleCos (Real.log 3) k)
    (hρ : ∀ k : ℤ, ρ k ≤ -(Real.log 2 / Real.sqrt 2) * Real.cos (Real.pi * k * Real.log 2 / Real.log 3)) :
    4 * Real.log 3 * ∑' k, coef (Real.log 3) v k * (c₀ + ω k / 2 + π k + ρ k) ≤ v ⬝ᵥ trunc (qWeil 3) N *ᵥ v := by
  rw [form_three]
  set L := Real.log 3 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hl23 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by norm_num)
  have hsum := coef_summable hL v
  have h0 : HasSum (fun k => 4 * L * coef L v k) (phiV L v 0) := by
    refine hasSum_of_eq (fun k => ?_) rfl (hasSum_phiV hL le_rfl hL.le v)
    simp
  have hΦ0 : 0 ≤ phiV L v 0 := h0.nonneg fun k => by have := coef_nonneg L v k; positivity
  have hE := levy_ge hL v ω hωB hω
  have hP := hasSum_pole hL v
  have hPle : ∑' k, 4 * L * coef L v k * π k ≤ ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * phiV L v y := by
    rw [← hP.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ hP.summable
    · exact mul_le_mul_of_nonneg_left (hπ k) (by have := coef_nonneg L v k; positivity)
    · exact ((summable_coef_mul hL v hπB).mul_left (4 * L)).congr fun k => by ring
  -- the prime 2: `−(log 2/√2) Φ(log 2) = Σ_k 4L ‖f̂_k‖² (−(log 2/√2) cos(πk log 2/L))`
  set S := Real.log 2 / Real.sqrt 2 with hS
  have H2 := (hasSum_phiV hL hl2 hl23 v).mul_left (-S)
  have hRle : ∑' k, 4 * L * coef L v k * ρ k ≤ -S * phiV L v (Real.log 2) := by
    rw [← H2.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ H2.summable
    · have := mul_le_mul_of_nonneg_left (hρ k) (by have := coef_nonneg L v k; positivity : 0 ≤ 4 * L * coef L v k)
      linarith
    · exact ((summable_coef_mul hL v hρB).mul_left (4 * L)).congr fun k => by ring
  have hA : archPair L (phiV L v) = cArch L * phiV L v 0 +
      (1 / 2) * ∫ y in (0:ℝ)..L, levyW y * (phiV L v 0 - phiV L v y) := by
    unfold archPair cArch; ring
  have hsω : Summable fun k => 4 * L * coef L v k * ω k :=
    ((summable_coef_mul hL v hωB).mul_left (4 * L)).congr fun k => by ring
  have hsπ : Summable fun k => 4 * L * coef L v k * π k :=
    ((summable_coef_mul hL v hπB).mul_left (4 * L)).congr fun k => by ring
  have hsρ : Summable fun k => 4 * L * coef L v k * ρ k :=
    ((summable_coef_mul hL v hρB).mul_left (4 * L)).congr fun k => by ring
  have hs0 : Summable fun k => 4 * L * coef L v k * c₀ := (hsum.mul_left (4 * L)).mul_right c₀
  have hexp : 4 * L * ∑' k, coef L v k * (c₀ + ω k / 2 + π k + ρ k)
      = c₀ * phiV L v 0 + (1 / 2) * ∑' k, 4 * L * coef L v k * ω k + ∑' k, 4 * L * coef L v k * π k
        + ∑' k, 4 * L * coef L v k * ρ k := by
    rw [← tsum_mul_left]
    have e1 : (fun k => 4 * L * (coef L v k * (c₀ + ω k / 2 + π k + ρ k)))
        = fun k => ((4 * L * coef L v k * c₀ + (1 / 2) * (4 * L * coef L v k * ω k)) + 4 * L * coef L v k * π k)
          + 4 * L * coef L v k * ρ k := by
      funext k; ring
    rw [e1, Summable.tsum_add ((hs0.add (hsω.mul_left _)).add hsπ) hsρ,
      Summable.tsum_add (hs0.add (hsω.mul_left _)) hsπ, Summable.tsum_add hs0 (hsω.mul_left _),
      tsum_mul_left, tsum_mul_right, h0.tsum_eq]
    ring
  rw [hexp, hA]
  have := mul_le_mul_of_nonneg_right hc hΦ0
  have hneg : -S * phiV L v (Real.log 2) = -(S * phiV L v (Real.log 2)) := by ring
  rw [hneg] at hRle
  linarith

end RH.OddThree

#print axioms RH.OddThree.form_three
#print axioms RH.OddThree.form_three_ge
