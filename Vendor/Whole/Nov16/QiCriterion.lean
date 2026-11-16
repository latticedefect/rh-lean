-- VENDORED from intake/raw/plans_2026-11-16/qi_criterion/QiCriterion.lean@eb7f0089 (whole file, sealed as it is; source sha256 e38b6150b45e9e4354077eb8538204dfb3e9987ec2102824039b976961b40844): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). `WeilCriterionK` with no hypothesis and no explicit formula. Positivity of the `ℚ(i)` form
-- `weilFormK` on even windows of zero pole moment at every level bounds one side of the dilation average of
-- `ψ(x) − x + ψ(x, χ₋₄)` on the mirror window of a short pole-free piece (`pfK_far_bound`); the one-sided door for that
-- reader (`QiDoor.ne_zero_of_oneSided_dilAvgPK`) then gives `ζ(s) · L(s, χ₋₄) ≠ 0` wherever `Re s > ½` and the pair's
-- multiplier is not zero, and the multiplier `−s · e^{(c−a)(s−½)} · (s(s − 1))² · (lap φ (s − ½))²` is not zero for
-- `s ≠ 0, 1` and a short nonnegative `φ` (the computation of `PhotonFreeDoor.zeta_ne_zero_of_photonFreePos`). An off-line
-- zero of `ξ` therefore buys a negative window, which is `WeilCriterionK`. Compile with `test.sh`. Intake only: not built,
-- not in the DAG.
import Vendor.Whole.Nov16.QiDoor

set_option autoImplicit false
noncomputable section

namespace RH.QiCriterion

open MeasureTheory Set Filter Topology
open RH.OneSided RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Plans.DedekindGaussian

/-- **Positivity of the `ℚ(i)` form at every level gives `ζ · L(·, χ₋₄) ≠ 0` right of the critical line, with no explicit
formula.** If `PFLevelK x` holds for every `x > 1`, then `ζ(s) · L(s, χ₋₄) ≠ 0` for every `s` with `Re s > ½`.
Proof path: the `ℚ(i)` route's door read through Landau's theorem; `pfK_far_bound` on the mirror window of a pole-free
piece of length `a = min(1/8, 1/(|Im s| + 1))`, margin `1/8`, and the one-sided door for `ψ(x) − x + ψ(x, χ₋₄)`. -/
theorem dedekindGaussian_ne_zero_of_pfLevelK (hpos : ∀ x : ℝ, 1 < x → PFLevelK x) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s * DirichletCharacter.LFunction chiC s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]
    exact mul_ne_zero riemannZeta_one_ne_zero LFunction_chiC_one_ne_zero
  have hden : 0 < |s.im| + 1 := by positivity
  have ha : 0 < min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := lt_min (by norm_num) (by positivity)
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = min (1 / 8 : ℝ) (1 / (|s.im| + 1)) := ⟨_, rfl⟩
  rw [← haeq] at ha
  have ha8 : a ≤ 1 / 8 := haeq ▸ min_le_left _ _
  have ha1 : a ≤ 1 / (|s.im| + 1) := haeq ▸ min_le_right _ _
  have haim : a * |s.im| ≤ 1 := by
    have h1 : a * |s.im| ≤ 1 / (|s.im| + 1) * |s.im| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 : 1 / (|s.im| + 1) * |s.im| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hden]
      linarith
    linarith
  obtain ⟨φ, hφ, hnn, hmid⟩ := exists_nonneg_bump ha
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have he : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
  have hXc : Continuous (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) :=
    continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
  have hX'c : Continuous (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) :=
    continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
      hp.hasCompactSupport
  have hL0 : 0 < a + a + 2 * (1 / 8 : ℝ) := by linarith
  have hw1 : 1 < Real.exp (a + a + 2 * (1 / 8 : ℝ)) := Real.one_lt_exp_iff.mpr hL0
  have hw2 : Real.exp (a + a + 2 * (1 / 8 : ℝ)) < 2 := by
    calc Real.exp (a + a + 2 * (1 / 8 : ℝ)) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlen
      _ = 2 := Real.exp_log (by norm_num)
  obtain ⟨C, hC⟩ := pfK_far_bound hpos hφ ha (by norm_num : (0 : ℝ) < 1 / 8) hlen
  refine ne_zero_of_oneSided_dilAvgPK
    (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
      (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + 1 / 8))
    (continuous_kap hXc hX'c _) (Real.exp (a + a + 2 * (1 / 8 : ℝ))) hw1 hw2 (-1) (Or.inr rfl)
    ((s.re - 1 / 2) / 2) he ⟨max C 0, 1, fun x hx => ?_⟩ s (by linarith) ?_
  · -- one side of the reader, from `pfK_far_bound`
    set P := dilAvgP (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
      (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + 1 / 8))
      (Real.exp (a + a + 2 * (1 / 8 : ℝ))) x with hP
    set Q := dilAvgChi (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
      (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + 1 / 8))
      (Real.exp (a + a + 2 * (1 / 8 : ℝ))) x with hQ
    have h := hC x hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hxp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hprod : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0]
      norm_num
    have key : -1 * (P + Q) = x ^ (1 / 2 : ℝ) * (-(x ^ (-(1 / 2 : ℝ)) * (P + Q))) := by
      linear_combination (P + Q) * hprod
    calc -1 * (P + Q) = x ^ (1 / 2 : ℝ) * (-(x ^ (-(1 / 2 : ℝ)) * (P + Q))) := key
      _ ≤ x ^ (1 / 2 : ℝ) * max C 0 := mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) hxp.le
      _ ≤ x ^ (1 / 2 + (s.re - 1 / 2) / 2) * max C 0 :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (le_max_right _ _)
      _ = max C 0 * x ^ (1 / 2 + (s.re - 1 / 2) / 2) := mul_comm _ _
  · -- the multiplier of a pole-free piece and its mirror image
    have hX : ∀ r, HasDerivAt (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
        (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) r) r :=
      hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    rw [dilMult_kap_eq hXc hX'c hX (a + 1 / 8) (by linarith) (crossCorr_zero_left hr hp (by linarith))
        (crossCorr_zero_right hr hp (by linarith)) s,
      integral_cexp_shift_eq_lap (X := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) (c := a + 1 / 8)
        (L := a + a + 2 * (1 / 8)) (fun r hr' => crossCorr_zero_left hr hp (by linarith))
        (fun r hr' => crossCorr_zero_right hr hp (by linarith)) (s - 1 / 2),
      lap_crossCorr hr hp, lap_reflect, neg_neg, lap_polePiece hφ]
    have hq : (s - 1 / 2) ^ 2 - 1 / 4 ≠ 0 := by
      have e : (s - 1 / 2) ^ 2 - 1 / 4 = s * (s - 1) := by ring
      rw [e]
      exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hmid0 : φ (a / 2) ≠ 0 := by
      rw [hmid]
      exact one_ne_zero
    have him : (s - 1 / 2).im = s.im := by simp
    have hlap : lap φ (s - 1 / 2) ≠ 0 := lap_ne_zero hφ hnn hmid0 (s - 1 / 2) (by rw [him]; exact haim)
    exact mul_ne_zero (neg_ne_zero.mpr hs0) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hq hlap)) (mul_ne_zero hq hlap)))

/-- **`WeilCriterionK`, proved.** For every zero `ρ` of `ξ` off the critical line there are a level `x > 1` and an even
window `G` at level `x` with zero pole moment and `weilFormK x G < 0`.
Proof path: the `ℚ(i)` route's classical input, by contraposition from `dedekindGaussian_ne_zero_of_pfLevelK`, the
sealed `xi_zero_iff` and `leaf_iff_thesisRH`; it replaces `ExplicitFormulaChi`, and the route's open input becomes
`PFLevelK` at every level. -/
theorem weilCriterionK : RH.QiChain.WeilCriterionK := by
  intro ρ hξ hσ _
  by_contra hne
  have hpos : ∀ x : ℝ, 1 < x → PFLevelK x := by
    intro x hx g hg hp
    by_contra hlt
    exact hne ⟨x, hx, g, hg, hp, not_le.mp hlt⟩
  have hleaf : RH.Hub.Leaf := fun s hs => left_ne_zero_of_mul (dedekindGaussian_ne_zero_of_pfLevelK hpos s hs)
  exact hσ (RH.Hub.leaf_iff_thesisRH.mp hleaf ρ ((RH.Thesis.Xi.xi_zero_iff ρ).mp hξ))

/-- **The `ℚ(i)` door with its classical input discharged.** `PFLevelK` at every level `x > 1` gives Mathlib's RH.
Proof path: the route's door `RH.QiChain.riemannHypothesis_of_pfLevelK` with `weilCriterionK`. -/
theorem riemannHypothesis_of_pfLevelK (hPF : ∀ x : ℝ, 1 < x → PFLevelK x) : _root_.RiemannHypothesis :=
  RH.QiChain.riemannHypothesis_of_pfLevelK weilCriterionK hPF

/-- **The same from level 4.** Level 3 is proved (`pfLevelK_three`), so `PFLevelK n` at every integer `n ≥ 4` gives
Mathlib's RH. Proof path: `RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four` with `weilCriterionK`. -/
theorem riemannHypothesis_of_pfLevelK_ge_four (hPF : ∀ n : ℕ, 4 ≤ n → PFLevelK n) : _root_.RiemannHypothesis :=
  RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four weilCriterionK hPF

end RH.QiCriterion

#print axioms RH.QiCriterion.dedekindGaussian_ne_zero_of_pfLevelK
#print axioms RH.QiCriterion.weilCriterionK
#print axioms RH.QiCriterion.riemannHypothesis_of_pfLevelK
#print axioms RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four
