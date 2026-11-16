-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/PhotonFreeDoor.lean@0daee1cd (whole file, sealed as it is; source sha256 c8b895392de657d4476bbee39dd773607560277dda65d19e6d4ecc494e1cb140): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). Positivity on even windows of zero pole moment gives zero-freeness right of
-- the critical line, with no explicit formula: the template for `WeilCriterionK` and `WeilCriterionE`.
-- The window is a pole-free piece `p = φ″ − φ/4` and its mirror image far apart (`mirrorWin`): it is even, has zero pole
-- moment, and after a translation it is the two-piece function `p(a − ·) + p(· − S)`; so `PhotonFreePositivity` bounds
-- one side of the far pairing of the pair `(p(a − ·), p)` (`neg_weilSB_le_of_photonFree`). The pair's multiplier is
-- `−s · e^{(c−a)(s−½)} · ((s−½)² − ¼)² · (lap φ (s−½))²`, non-zero for `s ≠ 0, 1` and a short nonnegative `φ`.
-- Compile against `.lake/intake_build`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.PieceTransform
import Definitions.Def_RH_Thesis_PhotonFree
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Hub_leaf_iff_thesisRH

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree

/-! ### The mirror window of a piece -/

/-- The reflection of a piece on `[0, a]` is a piece on `[0, a]`. -/
lemma isBump_reflect {a : ℝ} {u : ℝ → ℝ} (hu : IsBump 0 a u) : IsBump 0 a (fun w => u (a - w)) := by
  refine ⟨hu.smooth.comp (contDiff_const.sub contDiff_id), fun w hw => hu.support _ ?_⟩
  rcases hw with h | h
  · right; linarith
  · left; linarith

/-- The mirror window: the two-piece function `p(a − ·) + p(· − S)`, centred. It is `w ↦ p(−w − T) + p(w − T)` with
`T = (S − a)/2`: a piece and its mirror image. -/
def mirrorWin (a S : ℝ) (p : ℝ → ℝ) : ℝ → ℝ :=
  shift (-((S + a) / 2)) (fun w => p (a - w) + shift S p w)

lemma isBump_twoPiece {a S : ℝ} {p : ℝ → ℝ} (hp : IsBump 0 a p) (ha : 0 < a) (hS : a < S) :
    IsBump 0 (a + S) (fun w => p (a - w) + shift S p w) :=
  ((isBump_reflect hp).mono le_rfl (by linarith)).add ((hp.shift S).mono (by linarith) (by linarith))

/-- The mirror window is an even window at level `e^{S+a}`. -/
lemma isWindow_mirrorWin {a S : ℝ} {p : ℝ → ℝ} (hp : IsBump 0 a p) (ha : 0 < a) (hS : a < S) :
    IsWindow (Real.exp (S + a)) (mirrorWin a S p) := by
  have hsh := (isBump_twoPiece hp ha hS).shift (-((S + a) / 2))
  refine ⟨hsh.smooth, fun w => ?_, fun w hw => ?_⟩
  · show p (a - (-w - -((S + a) / 2))) + p (-w - -((S + a) / 2) - S)
      = p (a - (w - -((S + a) / 2))) + p (w - -((S + a) / 2) - S)
    rw [show a - (-w - -((S + a) / 2)) = w - -((S + a) / 2) - S by ring,
      show -w - -((S + a) / 2) - S = a - (w - -((S + a) / 2)) by ring, add_comm]
  · rw [Real.log_exp] at hw
    refine hsh.support w ?_
    rcases lt_abs.mp hw with h | h
    · right; linarith
    · left; linarith

/-- The mirror window of a pole-free piece has zero pole moment. -/
lemma poleMoment_mirrorWin {a S : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) (hS : a < S) :
    poleMoment (mirrorWin a S (polePiece φ)) = 0 := by
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have hw := (isBump_twoPiece hp ha hS).shift (-((S + a) / 2))
  have h1 : lap (polePiece φ) (1 / 2) = 0 := by
    rw [lap_polePiece hφ]
    norm_num
  have h2 : lap (polePiece φ) (-(1 / 2)) = 0 := by
    rw [lap_polePiece hφ]
    norm_num
  have key : ((poleMoment (mirrorWin a S (polePiece φ)) : ℝ) : ℂ) = 0 := by
    unfold mirrorWin
    rw [ofReal_poleMoment hw.continuous hw.hasCompactSupport, lap_shift, lap_add hr.continuous hr.hasCompactSupport (hp.shift S).continuous (hp.shift S).hasCompactSupport,
      lap_reflect, lap_shift, neg_neg, h1, h2]
    simp
  exact_mod_cast key

/-! ### Positivity on even pole-free windows is one side of the far pairing -/

/-- **Photon-free positivity gives the one-sided bound.** If the Weil form is nonnegative on every even window of zero
pole moment, then for a piece `φ` on `[0, a]` with pole-free piece `p = φ″ − φ/4`, and every `S > a`:
`−weilSB (p(a − ·)) (shift S p) ≤ (weilS (p(a − ·)) + weilS p)/2`.
Proof path: the mirror window is one even, pole-free test function; the hypothesis of the far-pairing door. -/
theorem neg_weilSB_le_of_photonFree (hpos : PhotonFreePositivity) {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) {S : ℝ} (hS : a < S) :
    -weilSB (fun w => polePiece φ (a - w)) (shift S (polePiece φ))
      ≤ (weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2 := by
  have hp := isBump_polePiece hφ
  have hwin := isWindow_mirrorWin hp ha hS
  have h0 : 0 ≤ weilForm (Real.exp (S + a)) (mirrorWin a S (polePiece φ)) :=
    hpos _ (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)) _ hwin
      (poleMoment_mirrorWin hφ ha hS)
  rw [← weilS_eq_weilForm (Real.exp_pos _) hwin] at h0
  have hsh : weilS (mirrorWin a S (polePiece φ))
      = weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w) :=
    weilS_shift (isBump_twoPiece hp ha hS) _
  rw [hsh] at h0
  have hsp := weilS_shift hp S
  unfold weilSB
  rw [hsp]
  linarith

/-! ### The door -/

/-- **Photon-free positivity gives zero-freeness right of the critical line, with no explicit formula.** If the Weil form
is nonnegative on every even window of zero pole moment, then `ζ(s) ≠ 0` for every `s` with `Re s > ½`.
Proof path: the far-pairing door on a pole-free piece and its mirror image; the argument the `ℚ(i)` and `ℚ(√−3)` routes
need for `WeilCriterionK` and `WeilCriterionE`, whose windows are even with zero pole moment. -/
theorem zeta_ne_zero_of_photonFreePos (hpos : PhotonFreePositivity) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1]
    exact riemannZeta_one_ne_zero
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
  refine zeta_ne_zero_of_oneSided_far hr hp ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen (-1) (Or.inr rfl)
    ((s.re - 1 / 2) / 2) he
    ⟨max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0, 1, fun x hx => ?_⟩ s
    (by linarith) ?_
  · have hS : a < Real.log x + (a + 1 / 8) := by
      have := Real.log_nonneg hx
      linarith
    have h1 := neg_weilSB_le_of_photonFree hpos hφ ha hS
    have hxe : 1 ≤ x ^ ((s.re - 1 / 2) / 2) := Real.one_le_rpow hx he.le
    have h2 : max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0
        ≤ max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0 * x ^ ((s.re - 1 / 2) / 2) :=
      le_mul_of_one_le_right (le_max_right _ _) hxe
    have h3 := le_max_left ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0
    linarith
  · have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
    have hXc : Continuous (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) :=
      continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
    have hX'c : Continuous (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) :=
      continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
        hp.hasCompactSupport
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

/-- **Photon-free positivity gives RH, with no explicit formula.**
Proof path: `zeta_ne_zero_of_photonFreePos` onto the sealed door; the sealed `photonFree_iff_rh` reaches the same
conclusion through the explicit formula. -/
theorem riemannHypothesis_of_photonFreePos (hpos : PhotonFreePositivity) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => zeta_ne_zero_of_photonFreePos hpos s hs)

/-- **An off-line zero buys an even window of zero pole moment with negative Weil form, with no explicit formula.**
For `ρ` with `ξ(ρ) = 0` and `Re ρ ≠ ½` there are `x > 1` and a window `G` at level `x` with `poleMoment G = 0` and
`weilForm x G < 0`.
Proof path: the statement of `WeilCriterionK` and `WeilCriterionE` with the form of `ℚ` in place of the field's form;
by contraposition from `zeta_ne_zero_of_photonFreePos`, the sealed `xi_zero_iff` and `leaf_iff_thesisRH`. -/
theorem exists_photonFree_window_neg_of_offLine (ρ : ℂ) (hξ : RH.Thesis.Xi.xi ρ = 0) (hσ : ρ.re ≠ 1 / 2) :
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilForm x G < 0 := by
  by_contra hne
  have hpos : PhotonFreePositivity := by
    intro x hx g hg hp
    by_contra hlt
    exact hne ⟨x, hx, g, hg, hp, not_le.mp hlt⟩
  have hleaf : RH.Hub.Leaf := fun s hs => zeta_ne_zero_of_photonFreePos hpos s hs
  exact hσ (RH.Hub.leaf_iff_thesisRH.mp hleaf ρ ((RH.Thesis.Xi.xi_zero_iff ρ).mp hξ))

end RH.OneSided

#print axioms RH.OneSided.exists_photonFree_window_neg_of_offLine
#print axioms RH.OneSided.isWindow_mirrorWin
#print axioms RH.OneSided.poleMoment_mirrorWin
#print axioms RH.OneSided.neg_weilSB_le_of_photonFree
#print axioms RH.OneSided.zeta_ne_zero_of_photonFreePos
#print axioms RH.OneSided.riemannHypothesis_of_photonFreePos
