import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_ConnectWeil
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenTwo.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Plans.Hammer.WidenTwo; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.WidenTwo

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The n = 2 kernel: Weil's archimedean kernel minus the prime 2. -/
noncomputable def K2 (τ : ℝ) : ℝ := archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)

lemma primeComb_two (g : ℝ → ℝ) : primeComb 2 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  unfold primeComb
  rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num]
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- **The n = 2 rung, exactly, in Fourier form**: on a photon-free level-3 window,
`weilForm 2 g = (1/π) ∫₀^∞ ĝ(τ)² (k(τ) − √2 log 2 cos(τ log 2)) dτ`. -/
theorem weilForm_two_fourier {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    weilForm 2 g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * K2 τ := by
  have hA := RH.ConnectWeil.archWin_all 3 g hg
  have hC : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)) (Set.Ioi 0) := by
    refine Integrable.integrableOn ?_
    refine (RH.Thesis.CC.integrable_cosTransform_sq hg).mul_bdd (c := 1) ?_ ?_
    · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun τ => by simpa using Real.abs_cos_le_one (τ * Real.log 2)
  have hspec := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg (Real.log 2)
  unfold weilForm
  rw [hM, primeComb_two, hspec]
  unfold K2
  simp_rw [mul_sub]
  rw [integral_sub hA (by simpa [mul_comm, mul_assoc, mul_left_comm] using hC.const_mul (Real.sqrt 2 * Real.log 2))]
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have e : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2))
      = Real.sqrt 2 * Real.log 2 * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2) := by
    rw [← integral_const_mul]; congr 1; ext τ; ring
  rw [e]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : Real.log 2 / Real.sqrt 2 * 2 = Real.sqrt 2 * Real.log 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
    linear_combination (-Real.log 2) * h2
  linear_combination (-(1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)) * key

/-- `widen_core` at `n = 2` is exactly the sign of that integral on photon-free level-3 windows. -/
theorem widenCore_two_iff :
    RH.ConnectWeil.WidenCore 2 ↔ ∀ g : ℝ → ℝ, IsWindow 3 g → poleMoment g = 0 →
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * K2 τ := by
  have hpi : 0 < 1 / Real.pi := by positivity
  constructor
  · intro H g hg hM
    have := H g (by norm_num; exact hg) hM
    rw [show ((2:ℕ):ℝ) = 2 by norm_num, weilForm_two_fourier hg hM] at this
    exact (mul_nonneg_iff_of_pos_left hpi).mp this
  · intro H g hg hM
    have hg3 : IsWindow 3 g := by norm_num at hg; exact hg
    rw [show ((2:ℕ):ℝ) = 2 by norm_num, weilForm_two_fourier hg3 hM]
    exact mul_nonneg hpi.le (H g hg3 hM)

end RH.Plans.Hammer.WidenTwo
