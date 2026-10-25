import RiemannHypothesis.BrandtTowerWitness

/-!
# A point-sampling obstruction to the raw Brandt `Q5` transfer

`BrandtTowerWitness.cCoef` samples a window at the isolated points `log m`, whereas the prime
part of `weilForm` samples its autocorrelation at `log m`.  These operations have different
kernels.  This file records one explicit witness at `x = 4`.

Let `L = log 2` and take the standard nonnegative even `ContDiffBump` centred at zero, with inner
radius `5L/8` and outer radius `3L/4`.  It vanishes at `log m` for every integer `m >= 2`, while
the bump and its translate by `L` overlap on an interval (and both equal one at `-L/2`).  Hence all
coefficients used by `Zmat` vanish at every Brandt level, but `autocorr g (log 2) > 0` and therefore
`primeComb 4 g > 0`.

The final theorem rules out only the literal correction

`Q5(bl N, 4, g) + (pole and archimedean side)`.

It does not rule out a tower built from translated-window/autocorrelation coefficients, a tower
with further residual terms, the separate Fourier-sampled witness in `FiniteBornPositivity`, or any
other route to RH.
-/

namespace RHClose.PointSampleTransferObstruction

open Filter MeasureTheory
open scoped ArithmeticFunction ContDiff
open RiemannHypothesis
open RiemannHypothesis.BrandtTowerWitness

/-- The first nontrivial logarithmic prime shift. -/
noncomputable def logTwo : ℝ := Real.log 2

theorem logTwo_pos : 0 < logTwo := by
  exact Real.log_pos (by norm_num)

theorem log_four_div_two : Real.log 4 / 2 = logTwo := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat, logTwo]
  ring

/-- A bump wider than `log 2 / 2`, so it overlaps its `log 2` translate, but narrower than
`log 2`, so every nontrivial `cCoef` point sample vanishes. -/
noncomputable def sampleBumpCore : ContDiffBump (0 : ℝ) :=
  ⟨5 * logTwo / 8, 3 * logTwo / 4, by
    have := logTwo_pos
    positivity, by
    have := logTwo_pos
    linarith⟩

/-- The explicit smooth window used by the obstruction. -/
noncomputable def sampleBump : ℝ → ℝ := sampleBumpCore

theorem sampleBump_nonneg (w : ℝ) : 0 ≤ sampleBump w :=
  sampleBumpCore.nonneg

theorem sampleBump_isWindow : IsWindow 4 sampleBump := by
  refine ⟨sampleBumpCore.contDiff, sampleBumpCore.neg, ?_⟩
  intro w hw
  apply sampleBumpCore.zero_of_le_dist
  rw [log_four_div_two] at hw
  rw [Real.dist_eq, sub_zero]
  change 3 * logTwo / 4 ≤ |w|
  linarith [logTwo_pos]

theorem sampleBump_half_logTwo_eq_one : sampleBump (logTwo / 2) = 1 := by
  apply sampleBumpCore.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |logTwo / 2 - 0| ≤ 5 * logTwo / 8
  have hhalf : 0 < logTwo / 2 := div_pos logTwo_pos (by norm_num)
  rw [sub_zero, abs_of_pos hhalf]
  linarith [logTwo_pos]

theorem sampleBump_neg_half_logTwo_eq_one : sampleBump (-logTwo / 2) = 1 := by
  change sampleBumpCore (-logTwo / 2) = 1
  have hneg : -logTwo / 2 = -(logTwo / 2) := by ring
  rw [hneg, sampleBumpCore.neg]
  exact sampleBump_half_logTwo_eq_one

theorem sampleBump_at_log_nat_eq_zero (m : ℕ) (hm : 2 ≤ m) :
    sampleBump (Real.log (m : ℝ)) = 0 := by
  apply sampleBumpCore.zero_of_le_dist
  have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog : logTwo ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by norm_num) hmreal
  have hmone : 1 ≤ m := by omega
  have hlognonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hmone)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlognonneg]
  change 3 * logTwo / 4 ≤ Real.log (m : ℝ)
  linarith [logTwo_pos]

/-- Every arithmetic coefficient that can occur in `Zmat` is zero. -/
theorem cCoef_sampleBump_zero (m : ℕ) : cCoef sampleBump m = 0 := by
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp [cCoef]
  · rw [cCoef, sampleBump_at_log_nat_eq_zero m hm, mul_zero]

theorem Zmat_sampleBump_zero (bl : BrandtLevel) : Zmat bl 4 sampleBump = 0 := by
  unfold Zmat
  apply Finset.sum_eq_zero
  intro m hm
  rw [cCoef_sampleBump_zero, zero_smul]

theorem eCoef_sampleBump_zero (bl : BrandtLevel) : eCoef bl 4 sampleBump = 0 := by
  unfold eCoef
  apply Finset.sum_eq_zero
  intro m hm
  rw [cCoef_sampleBump_zero]
  ring

/-- The raw point-sampled Born–Krein witness sees none of this window, at any Brandt level. -/
theorem Q5_sampleBump_zero (bl : BrandtLevel) : Q5 bl 4 sampleBump = 0 := by
  unfold Q5
  rw [Zmat_sampleBump_zero, eCoef_sampleBump_zero]
  simp

theorem sampleBump_autocorr_nonneg (u : ℝ) : 0 ≤ autocorr sampleBump u := by
  unfold autocorr
  apply MeasureTheory.integral_nonneg
  intro w
  exact mul_nonneg (sampleBump_nonneg w) (sampleBump_nonneg (w + u))

/-- The two copies overlap nontrivially at the first prime shift. -/
theorem sampleBump_autocorr_logTwo_pos : 0 < autocorr sampleBump logTwo := by
  unfold autocorr
  let F : ℝ → ℝ := fun w => sampleBump w * sampleBump (w + logTwo)
  have hFcont : Continuous F :=
    sampleBumpCore.continuous.mul
      (sampleBumpCore.continuous.comp (continuous_id.add continuous_const))
  have hFcomp : HasCompactSupport F := by
    exact sampleBumpCore.hasCompactSupport.mul_right
  have hFnonneg : 0 ≤ F := fun w =>
    mul_nonneg (sampleBump_nonneg w) (sampleBump_nonneg (w + logTwo))
  have hFne : F (-logTwo / 2) ≠ 0 := by
    change sampleBump (-logTwo / 2) * sampleBump (-logTwo / 2 + logTwo) ≠ 0
    rw [sampleBump_neg_half_logTwo_eq_one]
    have harg : -logTwo / 2 + logTwo = logTwo / 2 := by ring
    rw [harg, sampleBump_half_logTwo_eq_one]
    norm_num
  exact hFcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hFcomp hFnonneg hFne

/-- The actual Weil prime comb detects the same window strictly at `n = 2`. -/
theorem primeComb_four_sampleBump_pos : 0 < primeComb 4 sampleBump := by
  unfold primeComb
  refine Finset.sum_pos' ?_ ⟨2, ?_, ?_⟩
  · intro n hn
    exact mul_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (sampleBump_autocorr_nonneg _)
  · norm_num
  · have hLambda : 0 < Λ 2 := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      exact logTwo_pos
    have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hauto : 0 < autocorr sampleBump (Real.log (2 : ℝ)) := by
      exact sampleBump_autocorr_logTwo_pos
    exact mul_pos (div_pos hLambda hsqrt) hauto

/-- The comparison window with the same point-sample sequence as `sampleBump`. -/
def zeroWindow : ℝ → ℝ := fun _ => 0

theorem zeroWindow_isWindow : IsWindow 4 zeroWindow where
  smooth := contDiff_const
  even := by intro w; rfl
  support := by intro w hw; rfl

theorem cCoef_zeroWindow_zero (m : ℕ) : cCoef zeroWindow m = 0 := by
  simp [cCoef, zeroWindow]

theorem primeComb_four_zeroWindow : primeComb 4 zeroWindow = 0 := by
  simp [primeComb, autocorr, zeroWindow]

/-- `primeComb 4` does not factor through the complete sequence of current `cCoef` point samples,
even after restricting to genuine windows at level four.  The explicit bump and the zero window
have identical coefficient sequences and different prime-comb values. -/
theorem primeComb_four_not_factor_through_cCoef :
    ¬ ∃ recover : (ℕ → ℝ) → ℝ,
      ∀ g : ℝ → ℝ, IsWindow 4 g →
        primeComb 4 g = recover (fun m => cCoef g m) := by
  rintro ⟨recover, hrecover⟩
  have hbump := hrecover sampleBump sampleBump_isWindow
  have hzero := hrecover zeroWindow zeroWindow_isWindow
  have hcoeff : (fun m => cCoef sampleBump m) = (fun m => cCoef zeroWindow m) := by
    funext m
    rw [cCoef_sampleBump_zero, cCoef_zeroWindow_zero]
  have heq : primeComb 4 sampleBump = primeComb 4 zeroWindow := by
    calc
      primeComb 4 sampleBump = recover (fun m => cCoef sampleBump m) := hbump
      _ = recover (fun m => cCoef zeroWindow m) := congrArg recover hcoeff
      _ = primeComb 4 zeroWindow := hzero.symm
  rw [primeComb_four_zeroWindow] at heq
  exact (ne_of_gt primeComb_four_sampleBump_pos) heq

/-- The pole plus archimedean side of the displayed definition of `weilForm`. -/
noncomputable def archPoleSide (_x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 +
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)

theorem weilForm_eq_archPoleSide_sub_primeComb (x : ℝ) (g : ℝ → ℝ) :
    weilForm x g = archPoleSide x g - 2 * primeComb x g := by
  rfl

theorem weilForm_four_sampleBump_lt_archPoleSide :
    weilForm 4 sampleBump < archPoleSide 4 sampleBump := by
  rw [weilForm_eq_archPoleSide_sub_primeComb]
  linarith [primeComb_four_sampleBump_pos]

/-- No sequence of Brandt levels can repair the explicit arch/pole side through the current raw
point-sampled `Q5`: the proposed sequence is constant at the wrong value on `sampleBump`. -/
theorem not_tendsto_Q5_add_archPoleSide (bl : ℕ → BrandtLevel) :
    ¬ Filter.Tendsto
      (fun N => Q5 (bl N) 4 sampleBump + archPoleSide 4 sampleBump)
      Filter.atTop (nhds (weilForm 4 sampleBump)) := by
  intro hlim
  have hconst :
      (fun N => Q5 (bl N) 4 sampleBump + archPoleSide 4 sampleBump) =
        (fun _ : ℕ => archPoleSide 4 sampleBump) := by
    funext N
    rw [Q5_sampleBump_zero]
    ring
  have harch : Filter.Tendsto
      (fun N => Q5 (bl N) 4 sampleBump + archPoleSide 4 sampleBump)
      Filter.atTop (nhds (archPoleSide 4 sampleBump)) := by
    rw [hconst]
    exact tendsto_const_nhds
  have heq : archPoleSide 4 sampleBump = weilForm 4 sampleBump :=
    tendsto_nhds_unique harch hlim
  exact (ne_of_gt weilForm_four_sampleBump_lt_archPoleSide) heq

end RHClose.PointSampleTransferObstruction

/-! ## Complete public-declaration axiom manifest -/

#print axioms RHClose.PointSampleTransferObstruction.logTwo
#print axioms RHClose.PointSampleTransferObstruction.logTwo_pos
#print axioms RHClose.PointSampleTransferObstruction.log_four_div_two
#print axioms RHClose.PointSampleTransferObstruction.sampleBumpCore
#print axioms RHClose.PointSampleTransferObstruction.sampleBump
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_nonneg
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_isWindow
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_half_logTwo_eq_one
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_neg_half_logTwo_eq_one
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_at_log_nat_eq_zero
#print axioms RHClose.PointSampleTransferObstruction.cCoef_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.Zmat_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.eCoef_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.Q5_sampleBump_zero
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_autocorr_nonneg
#print axioms RHClose.PointSampleTransferObstruction.sampleBump_autocorr_logTwo_pos
#print axioms RHClose.PointSampleTransferObstruction.primeComb_four_sampleBump_pos
#print axioms RHClose.PointSampleTransferObstruction.zeroWindow
#print axioms RHClose.PointSampleTransferObstruction.zeroWindow_isWindow
#print axioms RHClose.PointSampleTransferObstruction.cCoef_zeroWindow_zero
#print axioms RHClose.PointSampleTransferObstruction.primeComb_four_zeroWindow
#print axioms RHClose.PointSampleTransferObstruction.primeComb_four_not_factor_through_cCoef
#print axioms RHClose.PointSampleTransferObstruction.archPoleSide
#print axioms RHClose.PointSampleTransferObstruction.weilForm_eq_archPoleSide_sub_primeComb
#print axioms RHClose.PointSampleTransferObstruction.weilForm_four_sampleBump_lt_archPoleSide
#print axioms RHClose.PointSampleTransferObstruction.not_tendsto_Q5_add_archPoleSide
