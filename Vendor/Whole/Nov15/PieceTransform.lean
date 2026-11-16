-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/PieceTransform.lean@0daee1cd (whole file, sealed as it is; source sha256 11e10bac5eca5647dc77f76fde71ac8addf4825374c2bac6945b0e0a1c7812d5): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). The two-sided transform `lap u z = ∫ e^{wz} u(w) dw` of a piece, and the
-- multiplier of a pair as a product: the transform of a cross-correlation is `lap u (−z) · lap v z` (`lap_crossCorr`,
-- Fubini), so the far-pairing multiplier is `−s · e^{c(s−½)} · lap u (½ − s) · lap v (s − ½)`. Translation, reflection,
-- derivative; the pole-free piece `φ″ − φ/4`, whose transform is `(z² − ¼) · lap φ z`; non-vanishing of `lap φ z` for a
-- nonnegative piece short against `1/|Im z|`. Compile against `.lake/intake_build`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.MultiplierCover

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep

/-- The two-sided transform of a piece: `∫ e^{wz} u(w) dw`. -/
def lap (u : ℝ → ℝ) (z : ℂ) : ℂ := ∫ w : ℝ, Complex.exp ((w : ℂ) * z) * ((u w : ℝ) : ℂ)

lemma continuous_lapIntegrand {u : ℝ → ℝ} (hu : Continuous u) (z : ℂ) :
    Continuous fun w : ℝ => Complex.exp ((w : ℂ) * z) * ((u w : ℝ) : ℂ) :=
  (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
    (Complex.continuous_ofReal.comp hu)

lemma integrable_lapIntegrand {u : ℝ → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) (z : ℂ) :
    Integrable fun w : ℝ => Complex.exp ((w : ℂ) * z) * ((u w : ℝ) : ℂ) :=
  (continuous_lapIntegrand hu z).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (hs.comp_left Complex.ofReal_zero))

/-! ### Linearity, translation, reflection -/

lemma lap_add {u v : ℝ → ℝ} (hu : Continuous u) (hus : HasCompactSupport u) (hv : Continuous v)
    (hvs : HasCompactSupport v) (z : ℂ) : lap (fun w => u w + v w) z = lap u z + lap v z := by
  unfold lap
  rw [← integral_add (integrable_lapIntegrand hu hus z) (integrable_lapIntegrand hv hvs z)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show Complex.exp ((w : ℂ) * z) * ((u w + v w : ℝ) : ℂ) = _
  push_cast
  ring

lemma lap_const_mul (c : ℝ) (u : ℝ → ℝ) (z : ℂ) : lap (fun w => c * u w) z = c * lap u z := by
  unfold lap
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show Complex.exp ((w : ℂ) * z) * ((c * u w : ℝ) : ℂ) = _
  push_cast
  ring

/-- Translating a piece multiplies its transform by `e^{tz}`. -/
lemma lap_shift (t : ℝ) (u : ℝ → ℝ) (z : ℂ) : lap (shift t u) z = Complex.exp (t * z) * lap u z := by
  unfold lap shift
  have h := integral_sub_right_eq_self (μ := volume)
    (fun w : ℝ => Complex.exp (((w + t : ℝ) : ℂ) * z) * ((u w : ℝ) : ℂ)) t
  simp only [sub_add_cancel] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show Complex.exp (((w + t : ℝ) : ℂ) * z) * ((u w : ℝ) : ℂ)
    = Complex.exp (t * z) * (Complex.exp ((w : ℂ) * z) * ((u w : ℝ) : ℂ))
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Reflecting a piece in `[0, a]`: `lap (u(a − ·)) z = e^{az} · lap u (−z)`. -/
lemma lap_reflect (a : ℝ) (u : ℝ → ℝ) (z : ℂ) :
    lap (fun w => u (a - w)) z = Complex.exp (a * z) * lap u (-z) := by
  unfold lap
  have h := integral_sub_left_eq_self
    (fun t : ℝ => Complex.exp (((a - t : ℝ) : ℂ) * z) * ((u t : ℝ) : ℂ)) (volume : Measure ℝ) a
  simp only [sub_sub_cancel] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show Complex.exp (((a - t : ℝ) : ℂ) * z) * ((u t : ℝ) : ℂ)
    = Complex.exp (a * z) * (Complex.exp ((t : ℂ) * -z) * ((u t : ℝ) : ℂ))
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### Derivative; the pole-free piece -/

/-- The transform of a derivative: `lap ψ′ z = −z · lap ψ z` (integration by parts on the line). -/
lemma lap_deriv {ψ ψ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hc : Continuous ψ) (hc' : Continuous ψ')
    (hs : HasCompactSupport ψ) (hs' : HasCompactSupport ψ') (z : ℂ) : lap ψ' z = -z * lap ψ z := by
  unfold lap
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
    intro t
    have h := ((hasDerivAt_id t).ofReal_comp.mul_const z).cexp
    simpa [mul_comm] using h
  have hψc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((ψ t : ℝ) : ℂ)) ((ψ' t : ℝ) : ℂ) t :=
    fun t => (hψ t).ofReal_comp
  have hi2 : Integrable ((fun t : ℝ => z * Complex.exp ((t : ℂ) * z)) * fun t : ℝ => ((ψ t : ℝ) : ℂ)) := by
    have h := (integrable_lapIntegrand hc hs z).const_mul z
    refine h.congr (Eventually.of_forall fun t => ?_)
    show z * (Complex.exp ((t : ℂ) * z) * ((ψ t : ℝ) : ℂ)) = z * Complex.exp ((t : ℂ) * z) * ((ψ t : ℝ) : ℂ)
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => Complex.exp ((t : ℂ) * z)) (u' := fun t : ℝ => z * Complex.exp ((t : ℂ) * z))
    (v := fun t : ℝ => ((ψ t : ℝ) : ℂ)) (v' := fun t : ℝ => ((ψ' t : ℝ) : ℂ))
    (fun t _ => hE t) (fun t _ => hψc t) (integrable_lapIntegrand hc' hs' z) hi2
    (integrable_lapIntegrand hc hs z)
  rw [key, neg_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show z * Complex.exp ((t : ℂ) * z) * ((ψ t : ℝ) : ℂ) = z * (Complex.exp ((t : ℂ) * z) * ((ψ t : ℝ) : ℂ))
  ring

/-- The pole-free piece of `φ`: `φ″ − φ/4`. -/
def polePiece (φ : ℝ → ℝ) : ℝ → ℝ := fun w => deriv (deriv φ) w + (-(1 / 4 : ℝ)) * φ w

lemma isBump_polePiece {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) : IsBump 0 a (polePiece φ) :=
  (isBump_deriv (isBump_deriv hφ)).add (hφ.const_mul _)

/-- **The transform of the pole-free piece** is `(z² − ¼) · lap φ z`: it vanishes at `z = ±½`, the pole.
Proof path: the multiplier of a pair of pole-free pieces vanishes only at `s = 0, 1`. -/
theorem lap_polePiece {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (z : ℂ) :
    lap (polePiece φ) z = (z ^ 2 - 1 / 4) * lap φ z := by
  have h1 := isBump_deriv hφ
  have h2 := isBump_deriv h1
  have hd1 : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (((hφ.smooth.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 φ).differentiable one_ne_zero).differentiableAt).hasDerivAt
  have hd2 : ∀ t, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t =>
    (((h1.smooth.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 (deriv φ)).differentiable
      one_ne_zero).differentiableAt).hasDerivAt
  have e1 := lap_deriv hd1 hφ.continuous h1.continuous hφ.hasCompactSupport h1.hasCompactSupport z
  have e2 := lap_deriv hd2 h1.continuous h2.continuous h1.hasCompactSupport h2.hasCompactSupport z
  have h3 := hφ.const_mul (-(1 / 4 : ℝ))
  unfold polePiece
  rw [lap_add h2.continuous h2.hasCompactSupport h3.continuous h3.hasCompactSupport, lap_const_mul, e2, e1]
  push_cast
  ring

/-- The pole moment is the transform at `z = −½`. -/
lemma ofReal_poleMoment {u : ℝ → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    ((RH.Thesis.poleMoment u : ℝ) : ℂ) = lap u (-(1 / 2)) := by
  have hint : Integrable fun w : ℝ => u w * Real.exp (-w / 2) :=
    (hu.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).integrable_of_hasCompactSupport hs.mul_right
  have h := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at h
  unfold RH.Thesis.poleMoment lap
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show ((u w * Real.exp (-w / 2) : ℝ) : ℂ) = Complex.exp ((w : ℂ) * (-(1 / 2))) * ((u w : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]
  congr 2
  push_cast
  ring

/-! ### Non-vanishing for a short nonnegative piece -/

/-- **The transform of a nonnegative piece does not vanish** at `z` when the piece is short: `a · |Im z| ≤ 1`.
Proof path: with `lap_polePiece`, the multiplier of a pair of pole-free pieces is non-zero away from `s = 0, 1`. -/
theorem lap_ne_zero {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) (hnn : ∀ w, 0 ≤ φ w) {w₀ : ℝ} (h0 : φ w₀ ≠ 0)
    (z : ℂ) (hz : a * |z.im| ≤ 1) : lap φ z ≠ 0 := by
  intro hJ
  have hcos : ∀ w : ℝ, ¬(w < 0 ∨ a < w) → 0 < Real.cos (w * z.im) := by
    intro w hw
    rw [not_or, not_lt, not_lt] at hw
    have hθ : |w * z.im| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hw.1]
      exact le_trans (mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)) hz
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩
  have hcont : Continuous fun w : ℝ => Real.exp (w * z.re) * Real.cos (w * z.im) * φ w :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).mul hφ.continuous
  have hpos : 0 < ∫ w : ℝ, Real.exp (w * z.re) * Real.cos (w * z.im) * φ w := by
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := w₀) hφ.hasCompactSupport.mul_left
      (fun w => ?_) ?_
    · show 0 ≤ Real.exp (w * z.re) * Real.cos (w * z.im) * φ w
      by_cases hw : w < 0 ∨ a < w
      · rw [hφ.support w hw, mul_zero]
      · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hcos w hw).le) (hnn w)
    · have hw₀ : ¬(w₀ < 0 ∨ a < w₀) := fun hw => h0 (hφ.support w₀ hw)
      exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (hcos w₀ hw₀).ne') h0
  have hcomm := Complex.reCLM.integral_comp_comm (integrable_lapIntegrand hφ.continuous hφ.hasCompactSupport z)
  unfold lap at hJ
  rw [hJ] at hcomm
  simp only [Complex.reCLM_apply, Complex.zero_re] at hcomm
  have hzero : ∫ w : ℝ, Real.exp (w * z.re) * Real.cos (w * z.im) * φ w = 0 := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) hcomm
    show Real.exp (w * z.re) * Real.cos (w * z.im) * φ w = (Complex.exp ((w : ℂ) * z) * ((φ w : ℝ) : ℂ)).re
    rw [Complex.re_mul_ofReal, Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linarith

/-! ### The transform of a cross-correlation is a product -/

/-- **The transform of a cross-correlation**: `lap (crossCorr u v) z = lap u (−z) · lap v z`.
Proof path: the multiplier of the far-pairing door in terms of the two pieces. -/
theorem lap_crossCorr {a b : ℝ} {u v : ℝ → ℝ} (hu : IsBump 0 a u) (hv : IsBump 0 b v) (z : ℂ) :
    lap (crossCorr u v) z = lap u (-z) * lap v z := by
  have hFc : Continuous fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * z) * ((u p.1 * v (p.1 + p.2) : ℝ) : ℂ) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp ((hu.continuous.comp continuous_fst).mul
        (hv.continuous.comp (continuous_fst.add continuous_snd))))
  have hFs : HasCompactSupport fun p : ℝ × ℝ =>
      Complex.exp ((p.2 : ℂ) * z) * ((u p.1 * v (p.1 + p.2) : ℝ) : ℂ) := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := a)).prod (isCompact_Icc (a := -a) (b := b))) ?_
    rintro ⟨w, r⟩ hx
    have hz : u w * v (w + r) = 0 := by
      by_cases hw : w < 0 ∨ a < w
      · rw [hu.support w hw, zero_mul]
      · rw [not_or, not_lt, not_lt] at hw
        have hr : r < -a ∨ b < r := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hx ⟨⟨hw.1, hw.2⟩, ⟨hcon.1, hcon.2⟩⟩
        rcases hr with hr | hr
        · rw [hv.support (w + r) (Or.inl (by linarith)), mul_zero]
        · rw [hv.support (w + r) (Or.inr (by linarith)), mul_zero]
    show Complex.exp ((r : ℂ) * z) * ((u w * v (w + r) : ℝ) : ℂ) = 0
    rw [hz, Complex.ofReal_zero, mul_zero]
  have hFi : Integrable (Function.uncurry fun (w r : ℝ) =>
      Complex.exp ((r : ℂ) * z) * ((u w * v (w + r) : ℝ) : ℂ)) (volume.prod volume) :=
    hFc.integrable_of_hasCompactSupport hFs
  have hL : ∀ r : ℝ, Complex.exp ((r : ℂ) * z) * ((crossCorr u v r : ℝ) : ℂ)
      = ∫ w : ℝ, Complex.exp ((r : ℂ) * z) * ((u w * v (w + r) : ℝ) : ℂ) := by
    intro r
    have hint : Integrable fun w : ℝ => u w * v (w + r) :=
      (hu.continuous.mul (hv.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
        hu.hasCompactSupport.mul_right
    have h := Complex.ofRealCLM.integral_comp_comm hint
    simp only [Complex.ofRealCLM_apply] at h
    unfold crossCorr
    rw [← h, integral_const_mul]
  have hR : ∀ w : ℝ, ∫ r : ℝ, Complex.exp ((r : ℂ) * z) * ((u w * v (w + r) : ℝ) : ℂ)
      = Complex.exp ((w : ℂ) * -z) * ((u w : ℝ) : ℂ) * lap v z := by
    intro w
    have h := integral_add_left_eq_self (μ := volume)
      (fun t : ℝ => Complex.exp (((t - w : ℝ) : ℂ) * z) * ((u w * v t : ℝ) : ℂ)) w
    simp only [add_sub_cancel_left] at h
    unfold lap
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show Complex.exp (((t - w : ℝ) : ℂ) * z) * ((u w * v t : ℝ) : ℂ)
      = Complex.exp ((w : ℂ) * -z) * ((u w : ℝ) : ℂ) * (Complex.exp ((t : ℂ) * z) * ((v t : ℝ) : ℂ))
    have he : Complex.exp (((t - w : ℝ) : ℂ) * z) = Complex.exp ((w : ℂ) * -z) * Complex.exp ((t : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    push_cast
    ring
  calc lap (crossCorr u v) z
      = ∫ r : ℝ, ∫ w : ℝ, Complex.exp ((r : ℂ) * z) * ((u w * v (w + r) : ℝ) : ℂ) :=
        integral_congr_ae (Eventually.of_forall fun r => hL r)
    _ = ∫ w : ℝ, ∫ r : ℝ, Complex.exp ((r : ℂ) * z) * ((u w * v (w + r) : ℝ) : ℂ) :=
        (integral_integral_swap hFi).symm
    _ = ∫ w : ℝ, Complex.exp ((w : ℂ) * -z) * ((u w : ℝ) : ℂ) * lap v z :=
        integral_congr_ae (Eventually.of_forall fun w => hR w)
    _ = lap u (-z) * lap v z := integral_mul_const _ _

/-- The multiplier's integral is the transform of `X`, up to the phase `e^{cz}`: for `X` vanishing left of `−c` and right of
`L − c`, `∫₀^L e^{yz} X(y − c) dy = e^{cz} · lap X z`. -/
lemma integral_cexp_shift_eq_lap {X : ℝ → ℝ} {c L : ℝ} (h0 : ∀ r, r ≤ -c → X r = 0)
    (hL : ∀ r, L - c < r → X r = 0) (z : ℂ) :
    ∫ y in (0 : ℝ)..L, Complex.exp (y * z) * ((X (y - c) : ℝ) : ℂ) = Complex.exp (c * z) * lap X z := by
  have hsupp : Function.support (fun y : ℝ => Complex.exp ((y : ℂ) * z) * ((X (y - c) : ℝ) : ℂ)) ⊆ Ioc 0 L := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hcon
    apply hy
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hcon
    rcases hcon with h | h
    · rw [h0 _ (by linarith), Complex.ofReal_zero, mul_zero]
    · rw [hL _ (by linarith), Complex.ofReal_zero, mul_zero]
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  exact lap_shift c X z

end RH.OneSided

#print axioms RH.OneSided.lap_polePiece
#print axioms RH.OneSided.lap_ne_zero
#print axioms RH.OneSided.lap_crossCorr
#print axioms RH.OneSided.integral_cexp_shift_eq_lap
