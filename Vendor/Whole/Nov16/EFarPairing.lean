-- VENDORED from intake/raw/plans_2026-11-16/eisenstein_criterion/EFarPairing.lean@ee90ad50 (whole file, sealed as it is; source sha256 18a80e169db79e0d6ec10b514b623636adb847ef3a0e166541bc5ac1f0d38a40): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). The far pairing of the `ℚ(√−3)` form on mirror windows: `KFarPairing.lean`
-- (`plans_2026-11-15/one_sided_riesz/`) with `χ₋₃` in place of `χ₋₄`. On an even window of zero pole moment,
-- `weilFormE ≤ 2 weilForm + 2 (primeComb − primeCombChi3) + (π + log 3) ‖g‖²` (`weilFormE_le_of_poleFree`: the sealed
-- `k_χ − k = π sech(πτ) + log 3` and Plancherel); on the mirror window of a pole-free piece the two prime combs are dilation
-- averages of `ψ(x) − x` and of `ψ(x, χ₋₃)`, by the general lemmas of `KFarPairing` (Abel summation with weights, the change
-- of variable, the combs and the pole integral of the mirror window). Hence `pfE_far_bound`: positivity of the `ℚ(√−3)` form
-- on even pole-free windows bounds one side of the dilation average of `ψ(x) − x + ψ(x, χ₋₃)` by `C x^{1/2}`.
-- Compile with `test.sh`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov16.ChiNeg3
import Vendor.Whole.Nov15.KFarPairing

set_option autoImplicit false
noncomputable section

namespace RH.EisCriterion

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.OneSided RH.EisChain RH.ChiGen
open scoped ArithmeticFunction

/-- **The `ℚ(√−3)` form against twice the form of `ℚ`.** On an even window of zero pole moment,
`weilFormE x g ≤ 2 weilForm x g + 2 (primeComb x g − primeCombChi3 x g) + (π + log 3) ∫ g²`.
Proof path: positivity of the `ℚ(√−3)` form then bounds the form of `ℚ` and the two prime combs from one side. -/
theorem weilFormE_le_of_poleFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilFormE x g ≤ 2 * weilForm x g + 2 * (primeComb x g - primeCombChi3 x g)
      + (Real.pi + Real.log 3) * ∫ w, g w ^ 2 := by
  set N := ∫ w, g w ^ 2 with hN
  set I := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ with hI
  set S := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) with hS
  set P := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 with hP
  have hint1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have hint0 : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcont : Continuous (fun τ : ℝ => Real.pi / Real.cosh (Real.pi * τ)) :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun τ => (Real.cosh_pos _).ne')
  have hbdd : ∀ τ : ℝ, ‖Real.pi / Real.cosh (Real.pi * τ)‖ ≤ Real.pi := by
    intro τ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
    exact div_le_self Real.pi_pos.le (Real.one_le_cosh _)
  have hint2 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) :=
    (hint0.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)).integrableOn
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi3 τ = I + S + Real.log 3 * P := by
    have hpt : ∀ τ, cosTransform g τ ^ 2 * archKernelChi3 τ
        = cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))
          + Real.log 3 * cosTransform g τ ^ 2 := by
      intro τ
      have := archKernelChi3_sub_archKernel τ
      rw [show archKernelChi3 τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 3) by linarith]
      ring
    simp_rw [hpt]
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) := hint1.add hint2
    have h3 : IntegrableOn (fun τ => Real.log 3 * cosTransform g τ ^ 2) (Set.Ioi 0) :=
      hint0.integrableOn.const_mul _
    rw [integral_add h12 h3, integral_add hint1 hint2, integral_const_mul]
  have hPl : P = Real.pi * N := RH.Thesis.Base.plancherel_window hg
  have hSle : S ≤ Real.pi * P := by
    have hmono := setIntegral_mono_on hint2 (hint0.integrableOn.const_mul Real.pi) measurableSet_Ioi
      (fun τ _ => (by
        have h1 : Real.pi / Real.cosh (Real.pi * τ) ≤ Real.pi := div_le_self Real.pi_pos.le (Real.one_le_cosh _)
        show cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) ≤ Real.pi * cosTransform g τ ^ 2
        nlinarith [sq_nonneg (cosTransform g τ)]))
    rw [integral_const_mul] at hmono
    exact hmono
  have hW : weilForm x g = (1 / Real.pi) * I - 2 * primeComb x g := by
    unfold weilForm
    rw [hM]
    ring
  have hK : weilFormE x g
      = weilForm x g + ((1 / Real.pi) * (I + S + Real.log 3 * P) - 2 * primeCombChi3 x g) := by
    unfold weilFormE weilFormChi3
    rw [hsplit]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have e0 : ∀ y : ℝ, (1 / Real.pi) * (Real.pi * y) = y := fun y => by
    rw [← mul_assoc, one_div_mul_cancel hpi0, one_mul]
  have h1 : (1 / Real.pi) * S ≤ Real.pi * N := by
    have h := mul_le_mul_of_nonneg_left hSle (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    rw [hPl, e0] at h
    exact h
  have e2 : (1 / Real.pi) * (I + S + Real.log 3 * P)
      = (1 / Real.pi) * I + (1 / Real.pi) * S + Real.log 3 * N := by
    rw [hPl, mul_add, mul_add, show Real.log 3 * (Real.pi * N) = Real.pi * (Real.log 3 * N) by ring, e0]
  rw [hK, hW, e2]
  have e3 : (Real.pi + Real.log 3) * N = Real.pi * N + Real.log 3 * N := by ring
  linarith

/-! ### Positivity of the `ℚ(√−3)` form is one side of a dilation average of `ψ(x) − x + ψ(x, χ₋₃)` -/

/-- **The far pairing of the `ℚ(√−3)` form, one side.** If the `ℚ(√−3)` form is nonnegative on every even window of zero
pole moment, then for a piece `φ` on `[0, a]` with pole-free piece `p = φ″ − φ/4`, the weight `kap` of the pair
`(p(a − ·), p)` and `w = e^{2a+2δ}`, there is a constant `C` with
`−x^(-1/2) · (dilAvgP kap w x + dilAvgGen chi3 kap w x) ≤ C` for all `x ≥ 1`.
Proof path: the hypothesis of the Landau door for the reader `ψ(x) − x + ψ(x, χ₋₃)` of `ζ · L(·, χ₋₃)`, from which
`WeilCriterionE` follows without the explicit formula of `L(·, χ₋₃)`. -/
theorem pfE_far_bound (hpos : ∀ x : ℝ, 1 < x → PFLevelE x) {a δ : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hδ : 0 < δ) (hlen : a + a + 2 * δ < Real.log 2) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -(x ^ (-(1 / 2 : ℝ)) *
          (dilAvgP (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
              (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + δ))
              (Real.exp (a + a + 2 * δ)) x
            + dilAvgGen chi3 (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
              (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + δ))
              (Real.exp (a + a + 2 * δ)) x)) ≤ C := by
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  set X : ℝ → ℝ := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) with hXdef
  set X' : ℝ → ℝ := crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) with hX'def
  have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
  have hdv := isBump_deriv hp
  have hXd : ∀ r : ℝ, HasDerivAt X (X' r) r := fun r =>
    hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport r
  have hXc : Continuous X := continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
  have hX'c : Continuous X' :=
    continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
      hp.hasCompactSupport
  have hXl : ∀ r : ℝ, r < -a → X r = 0 := fun r hr' => crossCorr_zero_left hr hp hr'
  have hXr : ∀ r : ℝ, a < r → X r = 0 := fun r hr' => crossCorr_zero_right hr hp hr'
  have hX'l : ∀ r : ℝ, r < -a → X' r = 0 := fun r hr' => crossCorr_zero_left hr hdv hr'
  have hz : ∀ r : ℝ, r ≤ -(a + δ) → X r = 0 ∧ X' r = 0 := fun r hr' =>
    ⟨hXl r (by linarith), hX'l r (by linarith)⟩
  have hcs : HasCompactSupport X :=
    HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) (fun r hr' => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr'
      rcases hr' with h | h
      · exact hXl r h
      · exact hXr r h)
  obtain ⟨Mx, hMx⟩ := hXc.bounded_above_of_compact_support hcs
  have hM : ∀ r : ℝ, |X r| ≤ Mx := fun r => by simpa using hMx r
  refine ⟨(weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ))
      + 2 * (Mx / (1 - Real.exp (-δ)) * (a + a + 3 * δ / 2))
      + (Real.pi + Real.log 3) / 2 * (autocorr (fun w => polePiece φ (a - w)) 0 + autocorr (polePiece φ) 0),
    fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.log x + (a + δ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (a + a + 2 * δ) := ⟨_, rfl⟩
  rw [← hw]
  have hSa : a < S := by rw [hS]; linarith
  have hw1 : 1 < w := by rw [hw, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hD0 : 0 < w * x := mul_pos hw0 hx0
  have h1D : 1 ≤ w * x := by nlinarith
  have hlogD : Real.log (w * x) = S + a + δ := by
    rw [Real.log_mul hw0.ne' hx0.ne', hw, Real.log_exp, hS]
    ring
  have hexpB : Real.exp (S + a + δ) = w * x := by rw [← hlogD, Real.exp_log hD0]
  have hlvlD : Real.exp (S + a) ≤ w * x := by
    rw [← hexpB]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlvl1 : 1 < Real.exp (S + a) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ha2 : a < Real.log 2 := by linarith
  -- positivity at the mirror window, and the bound against the form of `ℚ`
  have hwin := isWindow_mirrorWin hp ha hSa
  have hpm := poleMoment_mirrorWin hφ ha hSa
  have h0 : 0 ≤ weilFormE (Real.exp (S + a)) (mirrorWin a S (polePiece φ)) := hpos _ hlvl1 _ hwin hpm
  have hU := weilFormE_le_of_poleFree hwin hpm
  rw [integral_sq_eq_autocorr, autocorr_mirrorWin_zero hp ha hSa] at hU
  -- the form of `ℚ` on the mirror window
  have hsh : weilS (mirrorWin a S (polePiece φ))
      = weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w) :=
    weilS_shift (isBump_twoPiece hp ha hSa) _
  have hsp := weilS_shift hp S
  have hSB : weilSB (fun w => polePiece φ (a - w)) (shift S (polePiece φ))
      = (weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w)
          - weilS (fun w => polePiece φ (a - w)) - weilS (shift S (polePiece φ))) / 2 := rfl
  have hWF := weilS_eq_weilForm (Real.exp_pos (S + a)) hwin
  have hfar := weilSB_far_eq hr hp ha ha hδ hx
  rw [← hS, ← hw] at hfar
  have hτ := abs_le.mp (abs_tau_le (a := a) (b := a) (X := X) hδ (by linarith) hM hx S)
  -- the two prime combs
  have hc1 := comb_mirrorWin (fun _ => (1 : ℝ)) hp ha ha2 hSa hlvlD
  simp only [mul_one] at hc1
  have hpc : primeComb (Real.exp (S + a)) (mirrorWin a S (polePiece φ))
      = ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * Λ k := hc1
  have hpcχ : primeCombChi3 (Real.exp (S + a)) (mirrorWin a S (polePiece φ))
      = ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * (Λ k * chi3 k) :=
    comb_mirrorWin chi3 hp ha ha2 hSa hlvlD
  -- Abel summation and the change of variable
  have hFkD : Fk X S (w * x) = 0 := by
    unfold Fk
    rw [hlogD, hXr _ (by linarith), mul_zero]
  have hFk1 : Fk X S 1 = 0 := by
    unfold Fk
    rw [Real.log_one, zero_sub, hXl _ (by linarith), mul_zero]
  have hdF : ∀ t ∈ Icc (1 : ℝ) (w * x), HasDerivAt (Fk X S) (Fk' X X' S t) t :=
    fun t ht => hasDerivAt_Fk hXd S (lt_of_lt_of_le one_pos ht.1)
  have hcF : ContinuousOn (Fk' X X' S) (Icc (1 : ℝ) (w * x)) :=
    (continuousOn_Fk' hXc hX'c S).mono (fun t ht => lt_of_lt_of_le one_pos ht.1)
  have hbridge := sum_vonMangoldt_sub_integral_of_hasDerivAt (Fk X S) (Fk' X X' S) h1D hdF hcF
    (measurable_Fk' hXc hX'c S) hFk1 hFkD
  have hbridgeχ : ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * (Λ k * chi3 k)
      = -∫ t in (1 : ℝ)..(w * x), psiGen chi3 t * Fk' X X' S t :=
    sum_weight_eq_neg_integral (fun k => Λ k * chi3 k) (by simp) (Fk X S) (Fk' X X' S) h1D hdF hcF hFkD
  have hcv := integral_errP_Fk'_eq hXc hX'c (c := a + δ) (w := w) hx hw1 hz
  have hcvχ := integral_gen_Fk'_eq (psiGen chi3) (measurable_psiGen chi3)
    (fun t ht => (abs_psiGen_le chi3 abs_chi3_le ht).trans (le_add_of_nonneg_right zero_le_one)) hXc hX'c
    (c := a + δ) (w := w) hx hw1 hz
  rw [← hS] at hcv hcvχ
  have hdχ : dilAvgGen chi3 (kap X X' (a + δ)) w x = ∫ U in (1 : ℝ)..w, psiGen chi3 (x * U) * kap X X' (a + δ) U := rfl
  rw [← hdχ] at hcvχ
  have hpole := integral_pole_eq hXc S (S + a + δ)
  rw [hexpB, integral_pole_mirror_eq_zero hφ hSa (by linarith)] at hpole
  linarith [hτ.1, hτ.2]

end RH.EisCriterion

#print axioms RH.EisCriterion.weilFormE_le_of_poleFree
#print axioms RH.EisCriterion.pfE_far_bound
