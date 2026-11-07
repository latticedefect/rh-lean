import Scan.plans_2026_11_03.attack_thermal.ArchSplit
import Theorems.Thm_RH_LPMargin_digamma_duplication
import Theorems.Thm_RH_LPMargin_arch_split
open Complex

-- ArchSplit.digamma_dup from the sealed duplication
example (s : ℂ) (hs : 0 < s.re) :
    Complex.digamma s + Complex.digamma (s + 1/2) = 2 * Complex.digamma (2 * s) - 2 * Complex.log 2 := by
  have h := RH.LPMargin.digamma_duplication hs
  have e : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  rw [e] at h
  linear_combination (-2) * h

-- ArchSplit.archKernel_even_add_odd from sealed arch_split
example (τ : ℝ) :
    RH.Thesis.archKernel τ + AttackThermal.archKernelOdd τ
      = 2 * ((Complex.digamma (1 / 2 + (τ : ℂ) * I)).re - Real.log (2 * Real.pi)) := by
  have h := RH.LPMargin.arch_split τ
  have : RH.LPMargin.archOdd τ = AttackThermal.archKernelOdd τ := by
    unfold RH.LPMargin.archOdd AttackThermal.archKernelOdd; rfl
  rw [this] at h
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  linarith
