/-
The soft door: a lower bound for the Weil form that may grow like a power of the level.

The sealed `RH.OneSided.zeta_ne_zero_of_photonFreePos` (`Vendor/Whole/Nov15/PhotonFreeDoor.lean`) proves `ζ(s) ≠ 0` for
`Re s > ½` from `0 ≤ weilForm x g` on every even window of zero pole moment, through the far-pairing door
`zeta_ne_zero_of_oneSided_far`, which accepts a one-sided bound growing like `x^e` and returns no zero right of `½ + e`.
Positivity is used there once, on the mirror window of a pole-free piece. Here the same argument is run with

  `SoftLower e C`:  `−C · x^e · ∫ g² ≤ weilForm x g`  on every pole-free window `g` of every level `x > 1`.

* `integral_mirrorWin_sq_le`: the mirror window of a piece `p` has `∫ (mirror)² ≤ 4 ∫ p²`, whatever the distance;
* `neg_weilSB_le_of_softLower`: the one-sided bound of the far pairing, now with the term `C · e^{(S+a)e} · 2 ∫ p²`;
* `zeta_ne_zero_of_softLower`: `SoftLower e C` with `e > 0`, `C ≥ 0` gives `ζ(s) ≠ 0` for `Re s > ½ + e`;
* `riemannHypothesis_of_softLower`: `SoftLower e C_e` for every `e > 0` gives Mathlib's `RiemannHypothesis`;
* `softLower_zero_of_riemannHypothesis`, `riemannHypothesis_iff_softLower`: the converse and the equivalence;
* `riemannHypothesis_of_bddBelow`: one constant for all levels, `−C ∫ g² ≤ weilForm x g`, gives RH;
* `riemannHypothesis_of_lowerAt_rpow`: the same from lower bounds `LowerAt x (−C x^e)` of the full form.
-/
import Vendor.Whole.Nov15.PhotonFreeDoor
import Vendor.Whole.Nov17.LocalisedLimit
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree

/-- The Weil form is bounded below on pole-free windows by a power of the level: for every level `x > 1` and every
window `g` of level `x` with zero pole moment, `−C · x^e · ∫ g² ≤ weilForm x g`. Proof path: the one-sided route; the
hypothesis of the soft door, positivity with a loss that may grow with the level. -/
def SoftLower (e C : ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    -(C * x ^ e * ∫ w, g w ^ 2) ≤ weilForm x g

/-- The mirror window of a piece `p` on `[0, a]` has `∫ (mirror)² ≤ 4 ∫ p²`, at every distance `S`. Proof path: the
one-sided route; it keeps the `L²` size in `SoftLower` independent of the distance between the two pieces. -/
lemma integral_mirrorWin_sq_le {a S : ℝ} {p : ℝ → ℝ} (hp : IsBump 0 a p) (ha : 0 < a) (hS : a < S) :
    ∫ w, mirrorWin a S p w ^ 2 ≤ 4 * ∫ w, p w ^ 2 := by
  have hpt : ∀ w, mirrorWin a S p w = p ((a - S) / 2 - w) + p (w - (S - a) / 2) := by
    intro w
    simp only [mirrorWin, shift]
    rw [show a - (w - -((S + a) / 2)) = (a - S) / 2 - w by ring,
      show w - -((S + a) / 2) - S = w - (S - a) / 2 by ring]
  have hsq : Integrable fun w => p w ^ 2 := by
    have hc : Continuous fun w => p w * p w := hp.continuous.mul hp.continuous
    have hs : HasCompactSupport fun w => p w * p w := hp.hasCompactSupport.mul_left
    have e : (fun w => p w ^ 2) = fun w => p w * p w := by funext w; ring
    rw [e]
    exact hc.integrable_of_hasCompactSupport hs
  have hA : Integrable fun w => p ((a - S) / 2 - w) ^ 2 := hsq.comp_sub_left ((a - S) / 2)
  have hB : Integrable fun w => p (w - (S - a) / 2) ^ 2 := hsq.comp_sub_right ((S - a) / 2)
  have h2A : Integrable fun w => 2 * p ((a - S) / 2 - w) ^ 2 := hA.const_mul 2
  have h2B : Integrable fun w => 2 * p (w - (S - a) / 2) ^ 2 := hB.const_mul 2
  have hsum : Integrable fun w => 2 * p ((a - S) / 2 - w) ^ 2 + 2 * p (w - (S - a) / 2) ^ 2 := h2A.add h2B
  have hw := (isBump_twoPiece hp ha hS).shift (-((S + a) / 2))
  have hint : Integrable fun w => mirrorWin a S p w ^ 2 := by
    have hc : Continuous fun w => mirrorWin a S p w * mirrorWin a S p w := hw.continuous.mul hw.continuous
    have hs : HasCompactSupport fun w => mirrorWin a S p w * mirrorWin a S p w :=
      hw.hasCompactSupport.mul_left
    have e : (fun w => mirrorWin a S p w ^ 2) = fun w => mirrorWin a S p w * mirrorWin a S p w := by
      funext w; ring
    rw [e]
    exact hc.integrable_of_hasCompactSupport hs
  have hle : ∀ w, mirrorWin a S p w ^ 2 ≤ 2 * p ((a - S) / 2 - w) ^ 2 + 2 * p (w - (S - a) / 2) ^ 2 := by
    intro w
    rw [hpt w]
    nlinarith [sq_nonneg (p ((a - S) / 2 - w) - p (w - (S - a) / 2))]
  have e1 : ∫ w, p ((a - S) / 2 - w) ^ 2 = ∫ w, p w ^ 2 :=
    integral_sub_left_eq_self (fun w => p w ^ 2) volume ((a - S) / 2)
  have e2 : ∫ w, p (w - (S - a) / 2) ^ 2 = ∫ w, p w ^ 2 :=
    integral_sub_right_eq_self (fun w => p w ^ 2) ((S - a) / 2)
  have hsplit : ∫ w, (2 * p ((a - S) / 2 - w) ^ 2 + 2 * p (w - (S - a) / 2) ^ 2)
      = 2 * (∫ w, p ((a - S) / 2 - w) ^ 2) + 2 * (∫ w, p (w - (S - a) / 2) ^ 2) := by
    rw [integral_add h2A h2B, integral_const_mul, integral_const_mul]
  calc ∫ w, mirrorWin a S p w ^ 2
      ≤ ∫ w, (2 * p ((a - S) / 2 - w) ^ 2 + 2 * p (w - (S - a) / 2) ^ 2) := integral_mono hint hsum hle
    _ = 4 * ∫ w, p w ^ 2 := by
        rw [hsplit, e1, e2]
        ring

/-- **The soft bound gives the one-sided bound, with a loss.** If `SoftLower e C` holds with `C ≥ 0`, then for a piece
`φ` on `[0, a]` with pole-free piece `p = φ″ − φ/4`, and every `S > a`:
`−weilSB (p(a − ·)) (shift S p) ≤ (weilS (p(a − ·)) + weilS p)/2 + C · e^{(S+a)e} · 2 ∫ p²`. Proof path: the one-sided
route; the hypothesis of the far-pairing door, with the growth `x^e` that door allows. -/
theorem neg_weilSB_le_of_softLower {e C : ℝ} (hC : 0 ≤ C) (h : SoftLower e C) {a : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBump 0 a φ) (ha : 0 < a) {S : ℝ} (hS : a < S) :
    -weilSB (fun w => polePiece φ (a - w)) (shift S (polePiece φ))
      ≤ (weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2
        + C * Real.exp (S + a) ^ e * (2 * ∫ w, polePiece φ w ^ 2) := by
  have hp := isBump_polePiece hφ
  have hwin := isWindow_mirrorWin hp ha hS
  have h0 := h _ (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)) _ hwin
    (poleMoment_mirrorWin hφ ha hS)
  have hI := integral_mirrorWin_sq_le hp ha hS
  have hX : 0 ≤ C * Real.exp (S + a) ^ e := mul_nonneg hC (Real.rpow_nonneg (Real.exp_pos _).le _)
  have h1 : -(C * Real.exp (S + a) ^ e * (4 * ∫ w, polePiece φ w ^ 2))
      ≤ weilForm (Real.exp (S + a)) (mirrorWin a S (polePiece φ)) := by
    have := mul_le_mul_of_nonneg_left hI hX
    linarith
  rw [← weilS_eq_weilForm (Real.exp_pos _) hwin] at h1
  have hsh : weilS (mirrorWin a S (polePiece φ))
      = weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w) :=
    weilS_shift (isBump_twoPiece hp ha hS) _
  rw [hsh] at h1
  have hsp := weilS_shift hp S
  unfold weilSB
  rw [hsp]
  linarith

/-- **The soft door, graded.** If the Weil form is bounded below on pole-free windows by `−C · x^e · ∫ g²` at every
level `x`, with `e > 0` and `C ≥ 0`, then `ζ(s) ≠ 0` for every `s` with `Re s > ½ + e`. Proof path: the one-sided
route; the far-pairing door on a pole-free piece and its mirror image, the exponent of the loss being the width of the
strip left open. -/
theorem zeta_ne_zero_of_softLower {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C) (h : SoftLower e C) (s : ℂ)
    (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by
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
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  refine zeta_ne_zero_of_oneSided_far hr hp ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen (-1) (Or.inr rfl)
    e he
    ⟨max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0
        + C * Real.exp (2 * a + 1 / 8) ^ e * (2 * ∫ w, polePiece φ w ^ 2), 1, fun x hx => ?_⟩ s
    hs ?_
  · have hx0 : 0 < x := by linarith
    have hS : a < Real.log x + (a + 1 / 8) := by
      have := Real.log_nonneg hx
      linarith
    have h1 := neg_weilSB_le_of_softLower hC h hφ ha hS
    have hexp : Real.exp (Real.log x + (a + 1 / 8) + a) = x * Real.exp (2 * a + 1 / 8) := by
      rw [show Real.log x + (a + 1 / 8) + a = Real.log x + (2 * a + 1 / 8) by ring, Real.exp_add,
        Real.exp_log hx0]
    rw [hexp, Real.mul_rpow hx0.le (Real.exp_pos _).le] at h1
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx he.le
    have h2 : max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0
        ≤ max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0 * x ^ e :=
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
      have e' : (s - 1 / 2) ^ 2 - 1 / 4 = s * (s - 1) := by ring
      rw [e']
      exact mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hmid0 : φ (a / 2) ≠ 0 := by
      rw [hmid]
      exact one_ne_zero
    have him : (s - 1 / 2).im = s.im := by simp
    have hlap : lap φ (s - 1 / 2) ≠ 0 := lap_ne_zero hφ hnn hmid0 (s - 1 / 2) (by rw [him]; exact haim)
    exact mul_ne_zero (neg_ne_zero.mpr hs0) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hq hlap)) (mul_ne_zero hq hlap)))

/-- **The soft door.** If for every `e > 0` there is `C ≥ 0` with `−C · x^e · ∫ g² ≤ weilForm x g` on every pole-free
window of every level `x > 1`, then Mathlib's `RiemannHypothesis` holds. Proof path: a door of the one-sided route; its
hypothesis is positivity with a loss growing slower than every power of the level. -/
theorem riemannHypothesis_of_softLower (h : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ SoftLower e C) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs => by
    obtain ⟨C, hC, hsoft⟩ := h ((s.re - 1 / 2) / 2) (by linarith)
    exact zeta_ne_zero_of_softLower (by linarith) hC hsoft s (by linarith)

/-- Mathlib's `RiemannHypothesis` gives `SoftLower e 0` for every `e`: the Weil form is nonnegative on pole-free
windows. Proof path: the one-sided route; the converse of the soft door. -/
theorem softLower_zero_of_riemannHypothesis (hRH : _root_.RiemannHypothesis) (e : ℝ) : SoftLower e 0 := by
  intro x hx g hg hM
  have hpf : PhotonFreePositivity :=
    RH.Thesis.PhotonFree.photonFree_iff_rh.mpr (RH.Connections.thesisRH_iff_rh.mpr hRH)
  have := hpf x hx g hg hM
  simpa using this

/-- Mathlib's `RiemannHypothesis` holds exactly when, for every `e > 0`, the Weil form on pole-free windows is bounded
below by `−C · x^e · ∫ g²` at every level `x`, for some `C ≥ 0`. Proof path: the one-sided route; it states the route's
open input as a growth bound instead of a sign. -/
theorem riemannHypothesis_iff_softLower :
    _root_.RiemannHypothesis ↔ ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ SoftLower e C :=
  ⟨fun hRH e _ => ⟨0, le_rfl, softLower_zero_of_riemannHypothesis hRH e⟩, riemannHypothesis_of_softLower⟩

/-- If one constant `C ≥ 0` bounds the Weil form below at every level, `−C · ∫ g² ≤ weilForm x g` on pole-free
windows, then Mathlib's `RiemannHypothesis` holds. Proof path: a door of the one-sided route; the soft door with no
growth at all. -/
theorem riemannHypothesis_of_bddBelow (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      -(C * ∫ w, g w ^ 2) ≤ weilForm x g) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_softLower fun e he => ⟨C, hC, fun x hx g hg hM => by
    have h1 := h x hx g hg hM
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    have hI : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg fun w => sq_nonneg _
    have h2 : C * (∫ w, g w ^ 2) * 1 ≤ C * (∫ w, g w ^ 2) * x ^ e :=
      mul_le_mul_of_nonneg_left hxe (mul_nonneg hC hI)
    linarith⟩

/-- If for every `e > 0` the full Weil form at every level `x > 1` has the lower bound `−C x^e` against the `L²` norm
(`LowerAt x (−C x^e)`), for some `C ≥ 0`, then Mathlib's `RiemannHypothesis` holds. Proof path: a door joining the
one-sided route to the ground-state route; the bottom eigenvalue may be negative if it grows slower than every power of
the level. -/
theorem riemannHypothesis_of_lowerAt_rpow
    (h : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 1 < x → RH.Connections.NullWindow.LowerAt x (-(C * x ^ e))) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_softLower fun e he => by
    obtain ⟨C, hC, hl⟩ := h e he
    exact ⟨C, hC, fun x hx g hg _ => by
      have := hl x hx g hg
      linarith⟩

end RH.OneSided

#print axioms RH.OneSided.integral_mirrorWin_sq_le
#print axioms RH.OneSided.neg_weilSB_le_of_softLower
#print axioms RH.OneSided.zeta_ne_zero_of_softLower
#print axioms RH.OneSided.riemannHypothesis_of_softLower
#print axioms RH.OneSided.softLower_zero_of_riemannHypothesis
#print axioms RH.OneSided.riemannHypothesis_iff_softLower
#print axioms RH.OneSided.riemannHypothesis_of_bddBelow
#print axioms RH.OneSided.riemannHypothesis_of_lowerAt_rpow
