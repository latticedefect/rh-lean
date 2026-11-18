-- VENDORED from intake/raw/plans_2026-11-18/ramanujan_door/RamanujanDoor.lean@cfc7376eb (whole file, sealed as it is; source sha256 133d3d3abf85c780254774d578381737a565c7bb368ab6ec156720f783beb4b8): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The Ramanujan door on windows: the Weil form's Ramanujan bound at every dilation gives Mathlib's `RiemannHypothesis`.

On the finite side the count "at most one negative direction" rests on a field of `RH.BrandtTower`, `ramanujan`: off the
photon, `‖⟪w, T_ℓ w⟫‖ ≤ 2√ℓ ⟪w, w⟫`. On windows the bound is `RH.Plans.FillM3M7.RamanujanBound`,
`W(T_p v) ≤ 4 p W(v)` on pole-free windows, which `ramanujanBound_of_rh` derives from RH. Here the same bound, at every
dilation `t > 0` in place of `t = log p`, is a door:

  `DilationRamanujan`:  `weilForm y (g(· + t) + g(· − t)) ≤ 4 · weilForm y g`  on pole-free windows.

* `dilSym t g = g(· + t) + g(· − t)`; `heckeW_eq_smul_dilSym`: the record's `heckeW p` is `√p • dilSym (log p)`;
* `ramanujanBound_of_dilationRamanujan`: the bound at every dilation contains the record's `RamanujanBound`;
* `polePiece_symm`, `exists_symm_nonneg_bump`: a short nonnegative piece that is its own mirror image, and its pole-free
  piece `φ″ − φ/4`, which is then its own mirror image too;
* `dilSym_centred_eq_mirrorWin`: centred, such a piece is an even pole-free window `v`, and `dilSym (S/2) v` is the
  sealed `mirrorWin` of the piece (the two pieces a distance `S` apart);
* `weilSB_le_of_dilationRamanujan`: the bound at the dilation `S/2` is one side of the far pairing of the piece with its
  translate, `weilSB p(a − ·) (shift S p) ≤ (weilS p(a − ·) + weilS p)/2`: the side opposite to the one photon-free
  positivity gives (`neg_weilSB_le_of_photonFree`);
* `zeta_ne_zero_of_dilationRamanujan`: through the sealed far-pairing door `zeta_ne_zero_of_oneSided_far` with the sign
  `σ = 1`, `ζ(s) ≠ 0` for `Re s > ½`;
* `riemannHypothesis_of_dilationRamanujan`: the door;
* `weilForm_dilSym_le_of_RH`, `riemannHypothesis_iff_dilationRamanujan`: the converse (the sealed argument of
  `weilForm_heckeW_le_of_RH` with a real dilation) and the equivalence.

The far-pairing door asks for its bound at every large distance `S = log x + a + 1/8`, `x ≥ 1`, so the proof uses the
hypothesis at every dilation `t = S/2`: a half-line of dilations, starting below `1/8`. The dilations `log p` enter
through `ramanujanBound_of_dilationRamanujan` alone.
-/
import Vendor.Whole.Nov15.PhotonFreeDoor
import Vendor.Whole.Nov03.FillM3M7
import Definitions.Def_RH_NaturalHodge

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Thesis.PhotonFree
open scoped ContDiff

/-! ### The dilation and the bound -/

/-- The symmetric dilation of a function by `t`: `g(w + t) + g(w − t)`. Proof path: the Ramanujan door; the operator of
the record's `heckeW p` at a real distance `t` in place of `log p`. -/
def dilSym (t : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (w + t) + g (w - t)

/-- The record's Hecke operator on windows is `√p` times the symmetric dilation by `log p`. Proof path: the Ramanujan
door; it places the record's `RamanujanBound` inside `DilationRamanujan`. -/
theorem heckeW_eq_smul_dilSym (p : ℕ) (g : ℝ → ℝ) :
    RH.NaturalHodge.heckeW p g = Real.sqrt p • dilSym (Real.log p) g := by
  funext w
  simp only [RH.NaturalHodge.heckeW, dilSym, Pi.smul_apply, smul_eq_mul]

/-- **The Ramanujan bound of the Weil form at every dilation**: for every `t > 0`, every level `y > 1` and every window
`v` of level `y` with zero pole moment whose dilation is a window of level `y`,
`weilForm y (v(· + t) + v(· − t)) ≤ 4 · weilForm y v`. Proof path: the Ramanujan door; its hypothesis, the bound that
the finite side carries as the field `ramanujan`, stated for the window form. -/
def DilationRamanujan : Prop :=
  ∀ t : ℝ, 0 < t → ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (dilSym t v) → poleMoment v = 0 →
    weilForm y (dilSym t v) ≤ 4 * weilForm y v

/-- The Ramanujan bound at every dilation gives the record's `RamanujanBound` (the dilations `log p`). Proof path: the
Ramanujan door; the hypothesis of the door contains the bound the record states at the primes. -/
theorem ramanujanBound_of_dilationRamanujan (h : DilationRamanujan) : RH.Plans.FillM3M7.RamanujanBound := by
  intro p hp y hy v hv hTv hM
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpR
  have hd : dilSym (Real.log p) v = (Real.sqrt p)⁻¹ • RH.NaturalHodge.heckeW p v := by
    rw [heckeW_eq_smul_dilSym, smul_smul, inv_mul_cancel₀ hsp.ne', one_smul]
  have hW : IsWindow y (dilSym (Real.log p) v) := by
    rw [hd]
    exact RH.Plans.FillM3M7.isWindow_smul _ hTv
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h1 := h (Real.log p) hlog y hy v hv hW hM
  rw [heckeW_eq_smul_dilSym, RH.Plans.FillM3M7.weilForm_smul, Real.sq_sqrt hpR.le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hpR.le]

/-! ### A piece that is its own mirror image -/

/-- The pole-free piece `φ″ − φ/4` of a function with `φ(a − w) = φ(w)` has the same symmetry. Proof path: the Ramanujan
door; it makes the centred pole-free piece an even window. -/
lemma polePiece_symm {a : ℝ} {φ : ℝ → ℝ} (hsym : ∀ w, φ (a - w) = φ w) (w : ℝ) :
    polePiece φ (a - w) = polePiece φ w := by
  have e0 : φ = fun x => φ (a - x) := funext fun x => (hsym x).symm
  have h1 : ∀ x, deriv φ x = -deriv φ (a - x) := by
    intro x
    conv_lhs => rw [e0]
    exact deriv_comp_const_sub φ a x
  have e1 : deriv φ = fun x => -deriv φ (a - x) := funext h1
  have h2 : ∀ x, deriv (deriv φ) x = deriv (deriv φ) (a - x) := by
    intro x
    have hneg : deriv (fun x => -deriv φ (a - x)) x = -deriv (fun x => deriv φ (a - x)) x := by
      have e : (fun x => -deriv φ (a - x)) = -(fun x => deriv φ (a - x)) := rfl
      rw [e, deriv.neg]
    conv_lhs => rw [e1]
    rw [hneg, deriv_comp_const_sub (deriv φ) a x, neg_neg]
  show deriv (deriv φ) (a - w) + -(1 / 4 : ℝ) * φ (a - w) = deriv (deriv φ) w + -(1 / 4 : ℝ) * φ w
  rw [← h2 w, hsym w]

/-- For every `a > 0` there is a smooth nonnegative piece on `[0, a]`, not zero at the midpoint, with
`φ(a − w) = φ(w)`. Proof path: the Ramanujan door; the piece whose multiplier does not vanish and whose centred
pole-free piece is an even window. -/
lemma exists_symm_nonneg_bump {a : ℝ} (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, IsBump 0 a φ ∧ (∀ w, 0 ≤ φ w) ∧ φ (a / 2) ≠ 0 ∧ ∀ w, φ (a - w) = φ w := by
  obtain ⟨φ₀, h0, hnn, hmid⟩ := exists_nonneg_bump ha
  refine ⟨fun w => φ₀ w + φ₀ (a - w), h0.add (isBump_reflect h0), fun w => add_nonneg (hnn _) (hnn _), ?_,
    fun w => ?_⟩
  · show φ₀ (a / 2) + φ₀ (a - a / 2) ≠ 0
    rw [show a - a / 2 = a / 2 by ring, hmid]
    norm_num
  · show φ₀ (a - w) + φ₀ (a - (a - w)) = φ₀ w + φ₀ (a - w)
    rw [show a - (a - w) = w by ring, add_comm]

/-! ### The dilation of the centred piece is the mirror window -/

/-- Centred, a pole-free piece that is its own mirror image is an even window of zero pole moment, at every level
`e^{S + a}` with `S > a`. Proof path: the Ramanujan door; the window the bound is applied to. -/
lemma isWindow_centred {a S : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w)
    (hS : a < S) :
    IsWindow (Real.exp (S + a)) (shift (-(a / 2)) (polePiece φ)) ∧
      poleMoment (shift (-(a / 2)) (polePiece φ)) = 0 := by
  have hp := isBump_polePiece hφ
  have hps : ∀ w, polePiece φ (a - w) = polePiece φ w := polePiece_symm hsym
  have hcb := hp.shift (-(a / 2))
  refine ⟨⟨hcb.smooth, fun w => ?_, fun w hw => ?_⟩, ?_⟩
  · show polePiece φ (-w - -(a / 2)) = polePiece φ (w - -(a / 2))
    rw [← hps (w - -(a / 2))]
    congr 1
    ring
  · rw [Real.log_exp] at hw
    show polePiece φ (w - -(a / 2)) = 0
    refine hp.support _ ?_
    rcases lt_abs.mp hw with h' | h'
    · right; linarith
    · left; linarith
  · have h2 : lap (polePiece φ) (-(1 / 2)) = 0 := by
      rw [lap_polePiece hφ]
      norm_num
    have key : ((poleMoment (shift (-(a / 2)) (polePiece φ)) : ℝ) : ℂ) = 0 := by
      rw [ofReal_poleMoment hcb.continuous hcb.hasCompactSupport, lap_shift, h2, mul_zero]
    exact_mod_cast key

/-- The symmetric dilation by `S/2` of the centred piece is the mirror window of the piece at distance `S`. Proof path:
the Ramanujan door; it turns the bound at a dilation into a statement about the sealed `mirrorWin`. -/
lemma dilSym_centred_eq_mirrorWin {a S : ℝ} {φ : ℝ → ℝ} (hsym : ∀ w, φ (a - w) = φ w) :
    dilSym (S / 2) (shift (-(a / 2)) (polePiece φ)) = mirrorWin a S (polePiece φ) := by
  have hps : ∀ w, polePiece φ (a - w) = polePiece φ w := polePiece_symm hsym
  funext w
  show polePiece φ (w + S / 2 - -(a / 2)) + polePiece φ (w - S / 2 - -(a / 2))
    = polePiece φ (a - (w - -((S + a) / 2))) + polePiece φ (w - -((S + a) / 2) - S)
  rw [hps (w - -((S + a) / 2))]
  congr 2 <;> ring

/-! ### The bound is one side of the far pairing -/

/-- **The Ramanujan bound gives the one-sided bound.** For a piece `φ` on `[0, a]` with `φ(a − w) = φ(w)`, pole-free
piece `p = φ″ − φ/4`, and every `S > a`:
`weilSB (p(a − ·)) (shift S p) ≤ (weilS (p(a − ·)) + weilS p)/2`.
Proof path: the Ramanujan door; the hypothesis of the far-pairing door with the sign `σ = 1`, from the bound at the
dilation `S/2` on the centred piece. -/
theorem weilSB_le_of_dilationRamanujan (h : DilationRamanujan) {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hsym : ∀ w, φ (a - w) = φ w) {S : ℝ} (hS : a < S) :
    weilSB (fun w => polePiece φ (a - w)) (shift S (polePiece φ))
      ≤ (weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2 := by
  have hp := isBump_polePiece hφ
  have hwin := isWindow_mirrorWin hp ha hS
  obtain ⟨hcen, hpm⟩ := isWindow_centred hφ ha hsym hS
  have hdil := dilSym_centred_eq_mirrorWin (S := S) hsym
  have hy : 1 < Real.exp (S + a) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hR := h (S / 2) (by linarith) (Real.exp (S + a)) hy _ hcen (by rw [hdil]; exact hwin) hpm
  rw [hdil, ← weilS_eq_weilForm (Real.exp_pos _) hwin, ← weilS_eq_weilForm (Real.exp_pos _) hcen,
    weilS_shift hp (-(a / 2))] at hR
  have hsh : weilS (mirrorWin a S (polePiece φ))
      = weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w) :=
    weilS_shift (isBump_twoPiece hp ha hS) _
  rw [hsh] at hR
  have hsp := weilS_shift hp S
  have hu : weilS (fun w => polePiece φ (a - w)) = weilS (polePiece φ) := by
    rw [show (fun w => polePiece φ (a - w)) = polePiece φ from funext (polePiece_symm hsym)]
  unfold weilSB
  rw [hsp]
  linarith

/-! ### The door -/

/-- **The Ramanujan bound at every dilation gives zero-freeness right of the critical line.** If
`weilForm y (v(· + t) + v(· − t)) ≤ 4 · weilForm y v` on every window of zero pole moment and every `t > 0`, then
`ζ(s) ≠ 0` for every `s` with `Re s > ½`.
Proof path: the Ramanujan door; the far-pairing door on a pole-free piece that is its own mirror image and its
translate, with the sign opposite to the photon-free door's. -/
theorem zeta_ne_zero_of_dilationRamanujan (h : DilationRamanujan) (s : ℂ) (hs : 1 / 2 < s.re) :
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
  obtain ⟨φ, hφ, hnn, hmid0, hsym⟩ := exists_symm_nonneg_bump ha
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have hlen : a + a + 2 * (1 / 8 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have he : 0 < (s.re - 1 / 2) / 2 := by linarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  refine zeta_ne_zero_of_oneSided_far hr hp ha ha (by norm_num : (0 : ℝ) < 1 / 8) hlen 1 (Or.inl rfl)
    ((s.re - 1 / 2) / 2) he
    ⟨max ((weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ)) / 2) 0, 1, fun x hx => ?_⟩ s
    (by linarith) ?_
  · have hS : a < Real.log x + (a + 1 / 8) := by
      have := Real.log_nonneg hx
      linarith
    have h1 := weilSB_le_of_dilationRamanujan h hφ ha hsym hS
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
    have him : (s - 1 / 2).im = s.im := by simp
    have hlap : lap φ (s - 1 / 2) ≠ 0 := lap_ne_zero hφ hnn hmid0 (s - 1 / 2) (by rw [him]; exact haim)
    exact mul_ne_zero (neg_ne_zero.mpr hs0) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hq hlap)) (mul_ne_zero hq hlap)))

/-- **Door.** The Ramanujan bound of the Weil form at every dilation gives Mathlib's `RiemannHypothesis`.
Proof path: the Ramanujan door; `zeta_ne_zero_of_dilationRamanujan` onto the sealed `riemann_hypothesis_of_zeta_ne_zero`. -/
theorem riemannHypothesis_of_dilationRamanujan (h : DilationRamanujan) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => zeta_ne_zero_of_dilationRamanujan h s hs)

/-! ### The converse -/

/-- Under Mathlib's `RiemannHypothesis`, `weilForm y (v(· + t) + v(· − t)) ≤ 4 · weilForm y v` for every window `v` of
level `y` whose dilation is a window of level `y`, at every real `t`. Proof path: the Ramanujan door; its hypothesis is
no more than RH (translation invariance, the parallelogram law, and positivity at the odd function
`v(· + t) − v(· − t)`). -/
theorem weilForm_dilSym_le_of_RH (hRH : _root_.RiemannHypothesis) {y : ℝ} (hy : 0 < y) {t : ℝ} {v : ℝ → ℝ}
    (hv : IsWindow y v) (hTv : IsWindow y (dilSym t v)) :
    weilForm y (dilSym t v) ≤ 4 * weilForm y v := by
  have hvs : ContDiff ℝ ∞ v := hv.smooth
  have hvc := RH.Plans.FillM3M7.win_cs hv
  have has : ContDiff ℝ ∞ (fun w => v (w + t)) := hvs.comp (contDiff_id.add contDiff_const)
  have hbs : ContDiff ℝ ∞ (fun w => v (w + -t)) := hvs.comp (contDiff_id.add contDiff_const)
  have hac : HasCompactSupport (fun w => v (w + t)) := hvc.comp_homeomorph (Homeomorph.addRight t)
  have hbc : HasCompactSupport (fun w => v (w + -t)) := hvc.comp_homeomorph (Homeomorph.addRight (-t))
  set a : ℝ → ℝ := fun w => v (w + t) with ha
  set b : ℝ → ℝ := fun w => v (w + -t) with hb
  have hsm : ContDiff ℝ ∞ (a + b) := has.add hbs
  have hsc : HasCompactSupport (a + b) := hac.add hbc
  have hdm : ContDiff ℝ ∞ (a - b) := has.sub hbs
  have hdc : HasCompactSupport (a - b) := hac.sub hbc
  have hconvtest : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ (RH.WeilParity.conv f f) ∧ HasCompactSupport (RH.WeilParity.conv f f) :=
    fun hs hc => RH.FreeItems.isTest_conv ⟨hs, hc⟩
  obtain ⟨t1, c1⟩ := hconvtest hsm hsc
  obtain ⟨t2, c2⟩ := hconvtest hdm hdc
  obtain ⟨t3, c3⟩ := hconvtest has hac
  obtain ⟨t4, c4⟩ := hconvtest hbs hbc
  have par := RH.Plans.FillM3M7.conv_parallelogram has.continuous hac hbs.continuous hbc
  have hP : RH.Plans.FillM3M7.Phi (RH.WeilParity.conv (a + b) (a + b))
        + RH.Plans.FillM3M7.Phi (RH.WeilParity.conv (a - b) (a - b))
      = 2 * RH.Plans.FillM3M7.Phi (RH.WeilParity.conv a a)
        + 2 * RH.Plans.FillM3M7.Phi (RH.WeilParity.conv b b) := by
    have hadd := RH.Plans.FillM3M7.Phi_add (h1 := (2 : ℝ) • RH.WeilParity.conv a a)
      (h2 := (2 : ℝ) • RH.WeilParity.conv b b)
      (t3.const_smul (2 : ℝ)) (RH.Plans.FillM3M7.cs_smul 2 c3) (t4.const_smul (2 : ℝ))
      (RH.Plans.FillM3M7.cs_smul 2 c4)
    rw [← RH.Plans.FillM3M7.Phi_add t1 c1 t2 c2, par, hadd, RH.Plans.FillM3M7.Phi_smul,
      RH.Plans.FillM3M7.Phi_smul]
  have hconva : RH.WeilParity.conv a a = RH.WeilParity.conv v v := RH.Plans.FillM3M7.conv_shift v t
  have hconvb : RH.WeilParity.conv b b = RH.WeilParity.conv v v := RH.Plans.FillM3M7.conv_shift v (-t)
  rw [hconva, hconvb, RH.Plans.FillM3M7.Phi_conv_window hy hv] at hP
  have hpos := RH.Plans.FillM3M7.Phi_conv_nonneg_of_RH hRH hdm hdc
  have hd : dilSym t v = a + b := by
    funext w
    simp only [dilSym, ha, hb, Pi.add_apply, sub_eq_add_neg]
  have hTv' : RH.Plans.FillM3M7.Phi (RH.WeilParity.conv (dilSym t v) (dilSym t v)) = weilForm y (dilSym t v) :=
    RH.Plans.FillM3M7.Phi_conv_window hy hTv
  rw [← hTv', hd]
  linarith

/-- Mathlib's `RiemannHypothesis` gives the Ramanujan bound at every dilation. Proof path: the Ramanujan door; the
door's hypothesis follows from its conclusion. -/
theorem dilationRamanujan_of_riemannHypothesis (hRH : _root_.RiemannHypothesis) : DilationRamanujan :=
  fun _ _ _ hy _ hv hTv _ => weilForm_dilSym_le_of_RH hRH (by linarith) hv hTv

/-- Mathlib's `RiemannHypothesis` holds exactly when the Weil form satisfies the Ramanujan bound at every dilation.
Proof path: the Ramanujan door; the window form of the bound that the finite side assumes is RH itself. -/
theorem riemannHypothesis_iff_dilationRamanujan : _root_.RiemannHypothesis ↔ DilationRamanujan :=
  ⟨dilationRamanujan_of_riemannHypothesis, riemannHypothesis_of_dilationRamanujan⟩

end RH.OneSided

#print axioms RH.OneSided.ramanujanBound_of_dilationRamanujan
#print axioms RH.OneSided.weilSB_le_of_dilationRamanujan
#print axioms RH.OneSided.zeta_ne_zero_of_dilationRamanujan
#print axioms RH.OneSided.riemannHypothesis_of_dilationRamanujan
#print axioms RH.OneSided.riemannHypothesis_iff_dilationRamanujan
