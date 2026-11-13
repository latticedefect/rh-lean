import RiemannHypothesis.ExplicitFormulaWindows
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import RiemannHypothesis.ArchWeld
import RiemannHypothesis.ArchKernel

namespace RiemannHypothesis.GuinandWeil

open RiemannHypothesis MeasureTheory Filter
open RiemannHypothesis.ExplicitFormulaWindows

/-- One integration-by-parts step against the oscillatory kernel `e^{iτw}`:
for a `C¹`, compactly supported `F` with derivative `F'` (also continuous and
compactly supported) and `τ ≠ 0`, the oscillatory integral of `F` equals
`-(1/(iτ))` times that of `F'`. Boundary terms vanish since `F` is compactly
supported (the `_of_integrable` IBP: three compact-support integrabilities in
place of the boundary limits). -/
private lemma ibp_step (F F' : ℝ → ℂ) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFco : Continuous F) (hF'co : Continuous F')
    (hFcs : HasCompactSupport F) (hF'cs : HasCompactSupport F') :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = -(1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
  have hexpcont : Continuous (fun w : ℝ => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
    apply Complex.continuous_exp.comp; fun_prop
  set v : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) / ((τ : ℂ) * Complex.I)
    with hvdef
  have hvcont : Continuous v := hexpcont.div_const _
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => (τ : ℂ) * (w : ℂ) * Complex.I)
        ((τ : ℂ) * Complex.I) w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using (h1.const_mul (τ : ℂ)).mul_const Complex.I
    have hdiv := (hinner.cexp).div_const ((τ : ℂ) * Complex.I)
    rwa [mul_div_assoc, div_self hτI, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) :=
    (hFco.mul hexpcont).integrable_of_hasCompactSupport hFcs.mul_right
  have int2 : Integrable (fun w : ℝ => F' w * v w) :=
    (hF'co.mul hvcont).integrable_of_hasCompactSupport hF'cs.mul_right
  have int3 : Integrable (fun w : ℝ => F w * v w) :=
    (hFco.mul hvcont).integrable_of_hasCompactSupport hFcs.mul_right
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / ((τ : ℂ) * Complex.I)) *
            (F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-- Product rule for `P(w)·e^{cw}`: the derivative is `(P'(w) + c·P(w))·e^{cw}`.
The building block for the `C²` derivative ladder of `h = (g:ℂ)·e^{(σ-½)w}`. -/
private lemma deriv_Pcexp (c : ℂ) (P P' : ℝ → ℂ) (hP : ∀ w, HasDerivAt P (P' w) w) (w : ℝ) :
    HasDerivAt (fun w : ℝ => P w * Complex.exp (c * (w : ℂ)))
      ((P' w + c * P w) * Complex.exp (c * (w : ℂ))) w := by
  have e2 : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (Complex.exp (c * (w : ℂ)) * c) w := by
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    exact hinner.cexp
  have hm := (hP w).mul e2
  have hcalc : P' w * Complex.exp (c * (w : ℂ)) + P w * (Complex.exp (c * (w : ℂ)) * c)
      = (P' w + c * P w) * Complex.exp (c * (w : ℂ)) := by ring
  rwa [hcalc] at hm

/-- **W3 stage 1 — vertical-line decay**: on every vertical line the window
transform decays quadratically, by double integration by parts (windows are
smooth with compact support, so boundary terms die and two derivatives buy
`τ⁻²`). -/
lemma mellinWindow_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) :
    ∃ C : ℝ, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ^2) := by
  -- Smoothness ladder: g is `C^∞`, so `g`, `deriv g` are differentiable and
  -- `g`, `deriv g`, `deriv (deriv g)` are continuous.
  obtain ⟨hg_diff, hdg_C⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  obtain ⟨hdg_diff, hddg_C⟩ := contDiff_infty_iff_deriv.mp hdg_C
  have hg_cont : Continuous g := hg.smooth.continuous
  have hdg_cont : Continuous (deriv g) := hdg_C.continuous
  have hddg_cont : Continuous (deriv (deriv g)) := hddg_C.continuous
  have hg_hasDeriv : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun w => (hg_diff w).hasDerivAt
  have hdg_hasDeriv : ∀ w : ℝ, HasDerivAt (deriv g) (deriv (deriv g) w) w :=
    fun w => (hdg_diff w).hasDerivAt
  -- Compact support of g (window support ⊆ a compact box).
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  set c : ℂ := (σ : ℂ) - 1 / 2 with hcdef
  -- The dressed window `h = (g:ℂ)·e^{cw}` and its first two derivatives.
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (c * (w : ℂ)) with hh
  set h1 : ℝ → ℂ := fun w => (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) * Complex.exp (c * (w : ℂ))
    with hh1
  set h2 : ℝ → ℂ := fun w =>
      ((((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) + c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)))
        * Complex.exp (c * (w : ℂ)) with hh2
  have hcexpc : Continuous (fun w : ℝ => Complex.exp (c * (w : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- Continuity of h, h1, h2.
  have hh_cont : Continuous h := by
    rw [hh]; exact (Complex.continuous_ofReal.comp hg_cont).mul hcexpc
  have hh1_cont : Continuous h1 := by
    rw [hh1]
    exact ((Complex.continuous_ofReal.comp hdg_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))).mul hcexpc
  have hh2_cont : Continuous h2 := by
    rw [hh2]
    have cA : Continuous (fun w : ℝ => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hddg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdg_cont))
    have cB : Continuous (fun w : ℝ => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) :=
      (Complex.continuous_ofReal.comp hdg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))
    exact (cA.add (continuous_const.mul cB)).mul hcexpc
  -- Derivative chain: h' = h1, h1' = h2.
  have hderiv_h : ∀ w : ℝ, HasDerivAt h (h1 w) w := by
    intro w
    rw [hh, hh1]
    exact deriv_Pcexp c (fun w => (g w : ℂ)) (fun w => ((deriv g w : ℝ) : ℂ))
      (fun w => (hg_hasDeriv w).ofReal_comp) w
  have hderiv_h1 : ∀ w : ℝ, HasDerivAt h1 (h2 w) w := by
    intro w
    rw [hh1, hh2]
    exact deriv_Pcexp c (fun w => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))
      (fun w => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ))
      (fun w => ((hdg_hasDeriv w).ofReal_comp).add (((hg_hasDeriv w).ofReal_comp).const_mul c)) w
  -- Compact support of h, h1, h2, all supported inside `tsupport g`.
  have hzero : ∀ w : ℝ, w ∉ tsupport g →
      g w = 0 ∧ deriv g w = 0 ∧ deriv (deriv g) w = 0 := by
    have htdg : tsupport (deriv g) ⊆ tsupport g :=
      closure_minimal support_deriv_subset isClosed_closure
    intro w hw
    refine ⟨image_eq_zero_of_notMem_tsupport hw, ?_, ?_⟩
    · by_contra hne
      exact hw (support_deriv_subset (Function.mem_support.mpr hne))
    · by_contra hne
      exact hw (htdg (support_deriv_subset (Function.mem_support.mpr hne)))
  have hh_cs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, _, _⟩ := hzero w hc
    exact hw (by rw [hh]; simp [hg0])
  have hh1_cs : HasCompactSupport h1 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, _⟩ := hzero w hc
    exact hw (by rw [hh1]; simp [hg0, hdg0])
  have hh2_cs : HasCompactSupport h2 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, hddg0⟩ := hzero w hc
    exact hw (by rw [hh2]; simp [hg0, hdg0, hddg0])
  -- The window transform on the vertical line is the oscillatory integral of h.
  have hmw : ∀ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    intro τ
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh]
    have hexp : ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
        = c * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I := by rw [hcdef]; ring
    rw [hexp, Complex.exp_add]
    ring
  refine ⟨2 * (∫ w : ℝ, ‖h w‖) + 2 * (∫ w : ℝ, ‖h2 w‖), fun τ => ?_⟩
  rw [hmw τ]
  -- Per-τ analytic facts.
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hnormτI : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ∀ X : ℂ,
      ‖-(1 / ((τ : ℂ) * Complex.I)) * (-(1 / ((τ : ℂ) * Complex.I)) * X)‖ = (1 / τ ^ 2) * ‖X‖ := by
    intro X
    have h1n : ‖(1 : ℂ) / ((τ : ℂ) * Complex.I)‖ = 1 / |τ| := by
      rw [norm_div, norm_one, hnormτI]
    rw [norm_mul, norm_neg, norm_mul, norm_neg, h1n, ← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  have hIh_nonneg : 0 ≤ ∫ w : ℝ, ‖h w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hIh2_nonneg : 0 ≤ ∫ w : ℝ, ‖h2 w‖ := integral_nonneg (fun w => norm_nonneg _)
  -- Flat bound (all τ) and the τ⁻² bound (τ ≠ 0).
  have hflat : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ ∫ w : ℝ, ‖h w‖ := by
    calc ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, ‖h w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have htau2 : τ ≠ 0 → ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (1 / τ ^ 2) * ∫ w : ℝ, ‖h2 w‖ := by
    intro hτ
    rw [ibp_step h h1 τ hτ hderiv_h hh_cont hh1_cont hh_cs hh1_cs,
      ibp_step h1 h2 τ hτ hderiv_h1 hh1_cont hh2_cont hh1_cs hh2_cs, hconst]
    have hb : ‖∫ w : ℝ, h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w : ℝ, ‖h2 w‖ := by
      calc ‖∫ w : ℝ, h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖h2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖h2 w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    gcongr
  -- Assemble: `‖I‖·(1+τ²) = ‖I‖ + ‖I‖·τ² ≤ 2∫‖h‖ + 2∫‖h₂‖ = C`.
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
  have e1 : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ 2 * ∫ w : ℝ, ‖h w‖ := by linarith [hflat, hIh_nonneg]
  have e2 : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
      ≤ 2 * ∫ w : ℝ, ‖h2 w‖ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]; linarith [hIh2_nonneg]
    · have hb := htau2 h0
      calc ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
          ≤ ((1 / τ ^ 2) * ∫ w : ℝ, ‖h2 w‖) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ∫ w : ℝ, ‖h2 w‖ := by
            rw [mul_comm, ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 h0), one_mul]
        _ ≤ 2 * ∫ w : ℝ, ‖h2 w‖ := by linarith [hIh2_nonneg]
  have expand : ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
      = ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        + ‖∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2 := by ring
  rw [expand]
  linarith [e1, e2]

/-! ## Stage 1b — uniform decay over compact σ-intervals (landed 2026-07-05;
helper copies ibp_step2/deriv_Pcexp2 duplicate the private stage-1 helpers — golf-queue) -/

open RiemannHypothesis MeasureTheory Filter
open RiemannHypothesis.ExplicitFormulaWindows

/-- Local re-derivation of the private `ibp_step`: one integration-by-parts step
against `e^{iτw}`. -/
lemma ibp_step2 (F F' : ℝ → ℂ) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ w, HasDerivAt F (F' w) w)
    (hFco : Continuous F) (hF'co : Continuous F')
    (hFcs : HasCompactSupport F) (hF'cs : HasCompactSupport F') :
    (∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I))
      = -(1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
  have hτI : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
  have hexpcont : Continuous (fun w : ℝ => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
    apply Complex.continuous_exp.comp; fun_prop
  set v : ℝ → ℂ := fun w => Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) / ((τ : ℂ) * Complex.I)
    with hvdef
  have hvcont : Continuous v := hexpcont.div_const _
  have hv : ∀ w : ℝ, HasDerivAt v (Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) w := by
    intro w
    have hinner : HasDerivAt (fun w : ℝ => (τ : ℂ) * (w : ℂ) * Complex.I)
        ((τ : ℂ) * Complex.I) w := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) (1 : ℂ) w := (hasDerivAt_id w).ofReal_comp
      simpa using (h1.const_mul (τ : ℂ)).mul_const Complex.I
    have hdiv := (hinner.cexp).div_const ((τ : ℂ) * Complex.I)
    rwa [mul_div_assoc, div_self hτI, mul_one] at hdiv
  have int1 : Integrable (fun w : ℝ => F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) :=
    (hFco.mul hexpcont).integrable_of_hasCompactSupport hFcs.mul_right
  have int2 : Integrable (fun w : ℝ => F' w * v w) :=
    (hF'co.mul hvcont).integrable_of_hasCompactSupport hF'cs.mul_right
  have int3 : Integrable (fun w : ℝ => F w * v w) :=
    (hFco.mul hvcont).integrable_of_hasCompactSupport hFcs.mul_right
  have key : (∫ w : ℝ, F' w * v w)
      = (1 / ((τ : ℂ) * Complex.I)) *
          ∫ w : ℝ, F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    have hpt : (fun w : ℝ => F' w * v w)
        = fun w => (1 / ((τ : ℂ) * Complex.I)) *
            (F' w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)) := by
      funext w; simp only [hvdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hF x) (fun x _ => hv x) int1 int2 int3, key]
  ring

/-- Abstract `C²` decay: for `F` with continuous compactly supported derivative
ladder `F → F1 → F2`, the oscillatory integral decays like `1/(1+τ²)` with the
explicit constant `2∫‖F‖ + 2∫‖F2‖`. -/
lemma osc_decay_C2 (F F1 F2 : ℝ → ℂ)
    (hFco : Continuous F) (hF1co : Continuous F1) (hF2co : Continuous F2)
    (hFcs : HasCompactSupport F) (hF1cs : HasCompactSupport F1) (hF2cs : HasCompactSupport F2)
    (hd1 : ∀ w, HasDerivAt F (F1 w) w) (hd2 : ∀ w, HasDerivAt F1 (F2 w) w) (τ : ℝ) :
    ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (2 * (∫ w : ℝ, ‖F w‖) + 2 * (∫ w : ℝ, ‖F2 w‖)) / (1 + τ ^ 2) := by
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ = 1 := by
    intro w
    rw [show (τ : ℂ) * (w : ℂ) * Complex.I = ((τ * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (τ * w)
  have hnormτI : ‖(τ : ℂ) * Complex.I‖ = |τ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hconst : ∀ X : ℂ,
      ‖-(1 / ((τ : ℂ) * Complex.I)) * (-(1 / ((τ : ℂ) * Complex.I)) * X)‖ = (1 / τ ^ 2) * ‖X‖ := by
    intro X
    have h1n : ‖(1 : ℂ) / ((τ : ℂ) * Complex.I)‖ = 1 / |τ| := by
      rw [norm_div, norm_one, hnormτI]
    rw [norm_mul, norm_neg, norm_mul, norm_neg, h1n, ← mul_assoc]
    congr 1
    rw [div_mul_div_comm, one_mul, ← sq, sq_abs]
  have hIh_nonneg : 0 ≤ ∫ w : ℝ, ‖F w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hIh2_nonneg : 0 ≤ ∫ w : ℝ, ‖F2 w‖ := integral_nonneg (fun w => norm_nonneg _)
  have hflat : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ ∫ w : ℝ, ‖F w‖ := by
    calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        ≤ ∫ w : ℝ, ‖F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ w : ℝ, ‖F w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
  have htau2 : τ ≠ 0 → ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ (1 / τ ^ 2) * ∫ w : ℝ, ‖F2 w‖ := by
    intro hτ
    rw [ibp_step2 F F1 τ hτ hd1 hFco hF1co hFcs hF1cs,
      ibp_step2 F1 F2 τ hτ hd2 hF1co hF2co hF1cs hF2cs, hconst]
    have hb : ‖∫ w : ℝ, F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ ≤ ∫ w : ℝ, ‖F2 w‖ := by
      calc ‖∫ w : ℝ, F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
          ≤ ∫ w : ℝ, ‖F2 w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ w : ℝ, ‖F2 w‖ := by congr 1; funext w; rw [norm_mul, hnorm1 w, mul_one]
    gcongr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
  have e1 : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
      ≤ 2 * ∫ w : ℝ, ‖F w‖ := by linarith [hflat, hIh_nonneg]
  have e2 : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
      ≤ 2 * ∫ w : ℝ, ‖F2 w‖ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]; linarith [hIh2_nonneg]
    · have hb := htau2 h0
      calc ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2
          ≤ ((1 / τ ^ 2) * ∫ w : ℝ, ‖F2 w‖) * τ ^ 2 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ∫ w : ℝ, ‖F2 w‖ := by
            rw [mul_comm, ← mul_assoc, mul_one_div, div_self (pow_ne_zero 2 h0), one_mul]
        _ ≤ 2 * ∫ w : ℝ, ‖F2 w‖ := by linarith [hIh2_nonneg]
  have expand : ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
      = ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖
        + ‖∫ w : ℝ, F w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I)‖ * τ ^ 2 := by ring
  rw [expand]
  linarith [e1, e2]

/-- Local re-derivation of the private `deriv_Pcexp`: product rule for `P(w)·e^{cw}`. -/
lemma deriv_Pcexp2 (c : ℂ) (P P' : ℝ → ℂ) (hP : ∀ w, HasDerivAt P (P' w) w) (w : ℝ) :
    HasDerivAt (fun w : ℝ => P w * Complex.exp (c * (w : ℂ)))
      ((P' w + c * P w) * Complex.exp (c * (w : ℂ))) w := by
  have e2 : HasDerivAt (fun w : ℝ => Complex.exp (c * (w : ℂ)))
      (Complex.exp (c * (w : ℂ)) * c) w := by
    have hinner : HasDerivAt (fun w : ℝ => c * (w : ℂ)) c w := by
      simpa using ((hasDerivAt_id w).ofReal_comp).const_mul c
    exact hinner.cexp
  have hm := (hP w).mul e2
  have hcalc : P' w * Complex.exp (c * (w : ℂ)) + P w * (Complex.exp (c * (w : ℂ)) * c)
      = (P' w + c * P w) * Complex.exp (c * (w : ℂ)) := by ring
  rwa [hcalc] at hm

/-- On the window support, the real exponential weight `e^{c·w}` is dominated by
`E := e^{K·L}` whenever `|c| ≤ K` and the support radius is `≤ L`. -/
lemma exp_supp_bound (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hsupp : ∀ w, L < |w| → φ w = 0)
    (c K E : ℝ) (hK : 0 ≤ K) (hc : |c| ≤ K) (hE : Real.exp (K * L) ≤ E) :
    ∀ w, ‖φ w‖ * Real.exp (c * w) ≤ E * ‖φ w‖ := by
  intro w
  rcases le_or_gt (|w|) L with hw | hw
  · have hcw : c * w ≤ K * L := by
      calc c * w ≤ |c * w| := le_abs_self _
        _ = |c| * |w| := abs_mul c w
        _ ≤ K * L := mul_le_mul hc hw (abs_nonneg _) hK
    have hexp : Real.exp (c * w) ≤ E := le_trans (Real.exp_le_exp.mpr hcw) hE
    calc ‖φ w‖ * Real.exp (c * w) ≤ ‖φ w‖ * E :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = E * ‖φ w‖ := mul_comm _ _
  · rw [hsupp w hw]; simp

/-- **W3 stage 1b — decay uniform over a compact σ-interval**: one constant
serves every vertical line with real part in `[a, b]`. -/
lemma mellinWindow_decay_uniform (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (a b : ℝ) :
    ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C / (1 + τ^2) := by
  -- σ-independent smoothness ladder of g.
  obtain ⟨hg_diff, hdg_C⟩ := contDiff_infty_iff_deriv.mp hg.smooth
  obtain ⟨hdg_diff, hddg_C⟩ := contDiff_infty_iff_deriv.mp hdg_C
  have hg_cont : Continuous g := hg.smooth.continuous
  have hdg_cont : Continuous (deriv g) := hdg_C.continuous
  have hddg_cont : Continuous (deriv (deriv g)) := hddg_C.continuous
  have hg_hasDeriv : ∀ w : ℝ, HasDerivAt g (deriv g w) w := fun w => (hg_diff w).hasDerivAt
  have hdg_hasDeriv : ∀ w : ℝ, HasDerivAt (deriv g) (deriv (deriv g) w) w :=
    fun w => (hdg_diff w).hasDerivAt
  -- Compact support ladder for g, g', g''.
  have hgcs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2)) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have hdgcs : HasCompactSupport (deriv g) := hgcs.deriv
  have hddgcs : HasCompactSupport (deriv (deriv g)) := hgcs.deriv.deriv
  -- Support radius facts.
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hsupp_g : ∀ w, L < |w| → g w = 0 := hg.support
  have htsupp_g : tsupport g ⊆ Set.Icc (-L) L := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hg.support w h))
  have htdg : tsupport (deriv g) ⊆ tsupport g :=
    closure_minimal support_deriv_subset isClosed_closure
  have htddg : tsupport (deriv (deriv g)) ⊆ tsupport g :=
    (closure_minimal support_deriv_subset isClosed_closure).trans htdg
  have hsupp_dg : ∀ w, L < |w| → deriv g w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      have hin : w ∈ Set.Icc (-L) L := htsupp_g (htdg hmem)
      rw [Set.mem_Icc] at hin
      exact (not_le.mpr hw) (abs_le.mpr hin))
  have hsupp_ddg : ∀ w, L < |w| → deriv (deriv g) w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      have hin : w ∈ Set.Icc (-L) L := htsupp_g (htddg hmem)
      rw [Set.mem_Icc] at hin
      exact (not_le.mpr hw) (abs_le.mpr hin))
  have hzero : ∀ w : ℝ, w ∉ tsupport g →
      g w = 0 ∧ deriv g w = 0 ∧ deriv (deriv g) w = 0 := by
    intro w hw
    exact ⟨image_eq_zero_of_notMem_tsupport hw,
      image_eq_zero_of_notMem_tsupport (fun h => hw (htdg h)),
      image_eq_zero_of_notMem_tsupport (fun h => hw (htddg h))⟩
  -- Uniform constants over `[a, b]`.
  set K : ℝ := |a - 1/2| + |b - 1/2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  -- The uniform envelope `ψ` for the second-derivative window.
  set ψ : ℝ → ℝ := fun w => ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖ with hψdef
  have hψnonneg : ∀ w, 0 ≤ ψ w := by intro w; rw [hψdef]; positivity
  have hsupp_ψ : ∀ w, L < |w| → ψ w = 0 := by
    intro w hw
    simp only [hψdef]
    rw [hsupp_g w hw, hsupp_dg w hw, hsupp_ddg w hw]
    simp
  have hψcont : Continuous ψ := by
    rw [hψdef]
    exact ((hddg_cont.norm).add (continuous_const.mul hdg_cont.norm)).add
      (continuous_const.mul hg_cont.norm)
  have hψcs : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hsupp_ψ w h))
  -- Integrability of the two real envelopes.
  have hint_gn : Integrable (fun w => ‖g w‖) :=
    (hg_cont.norm).integrable_of_hasCompactSupport hgcs.norm
  have hint_ψ : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψcs
  -- The uniform constant.
  refine ⟨2 * (E * ∫ w, ‖g w‖) + 2 * (E * ∫ w, ψ w), ?_⟩
  intro σ hσ τ
  rw [Set.mem_Icc] at hσ
  obtain ⟨hσa, hσb⟩ := hσ
  have hσc : |σ - 1/2| ≤ K := by
    rw [hKdef, abs_le]
    refine ⟨?_, ?_⟩
    · nlinarith [neg_abs_le (a - 1/2), abs_nonneg (b - 1/2), hσa]
    · nlinarith [le_abs_self (b - 1/2), abs_nonneg (a - 1/2), hσb]
  -- The dressed window `h = (g:ℂ)·e^{cw}` and its first two derivatives at this `σ`.
  set c : ℂ := (σ : ℂ) - 1 / 2 with hcdef
  set h : ℝ → ℂ := fun w => (g w : ℂ) * Complex.exp (c * (w : ℂ)) with hh
  set h1 : ℝ → ℂ := fun w => (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) * Complex.exp (c * (w : ℂ))
    with hh1
  set h2 : ℝ → ℂ := fun w =>
      ((((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
          c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)))
        * Complex.exp (c * (w : ℂ)) with hh2
  have hcexpc : Continuous (fun w : ℝ => Complex.exp (c * (w : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hh_cont : Continuous h := by
    rw [hh]; exact (Complex.continuous_ofReal.comp hg_cont).mul hcexpc
  have hh1_cont : Continuous h1 := by
    rw [hh1]
    exact ((Complex.continuous_ofReal.comp hdg_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))).mul hcexpc
  have hh2_cont : Continuous h2 := by
    rw [hh2]
    have cA : Continuous (fun w : ℝ => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp hddg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hdg_cont))
    have cB : Continuous (fun w : ℝ => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)) :=
      (Complex.continuous_ofReal.comp hdg_cont).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hg_cont))
    exact (cA.add (continuous_const.mul cB)).mul hcexpc
  have hderiv_h : ∀ w : ℝ, HasDerivAt h (h1 w) w := by
    intro w
    rw [hh, hh1]
    exact deriv_Pcexp2 c (fun w => (g w : ℂ)) (fun w => ((deriv g w : ℝ) : ℂ))
      (fun w => (hg_hasDeriv w).ofReal_comp) w
  have hderiv_h1 : ∀ w : ℝ, HasDerivAt h1 (h2 w) w := by
    intro w
    rw [hh1, hh2]
    exact deriv_Pcexp2 c (fun w => ((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))
      (fun w => ((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ))
      (fun w => ((hdg_hasDeriv w).ofReal_comp).add (((hg_hasDeriv w).ofReal_comp).const_mul c)) w
  have hh_cs : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, _, _⟩ := hzero w hc
    exact hw (by rw [hh]; simp [hg0])
  have hh1_cs : HasCompactSupport h1 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, _⟩ := hzero w hc
    exact hw (by rw [hh1]; simp [hg0, hdg0])
  have hh2_cs : HasCompactSupport h2 := by
    apply HasCompactSupport.of_support_subset_isCompact hgcs
    intro w hw
    by_contra hc
    obtain ⟨hg0, hdg0, hddg0⟩ := hzero w hc
    exact hw (by rw [hh2]; simp [hg0, hdg0, hddg0])
  have hmw : mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      = ∫ w : ℝ, h w * Complex.exp ((τ : ℂ) * (w : ℂ) * Complex.I) := by
    unfold mellinWindow
    congr 1
    funext w
    simp only [hh]
    have hexp : ((σ : ℂ) + (τ : ℂ) * Complex.I - 1 / 2) * (w : ℂ)
        = c * (w : ℂ) + (τ : ℂ) * (w : ℂ) * Complex.I := by rw [hcdef]; ring
    rw [hexp, Complex.exp_add]
    ring
  -- Uniform pointwise domination of the norms.
  have hnexp : ∀ w : ℝ, ‖Complex.exp (c * (w : ℂ))‖ = Real.exp ((σ - 1/2) * w) := by
    intro w
    rw [show c * (w : ℂ) = (((σ - 1/2) * w : ℝ) : ℂ) by rw [hcdef]; push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hcnorm : ‖c‖ ≤ K := by
    have : ‖c‖ = |σ - 1/2| := by
      rw [show c = (((σ - 1/2 : ℝ)) : ℂ) by rw [hcdef]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [this]; exact hσc
  have hh_bd : ∀ w, ‖h w‖ ≤ E * ‖g w‖ := by
    intro w
    have : ‖h w‖ = ‖g w‖ * Real.exp ((σ - 1/2) * w) := by
      simp only [hh, norm_mul, Complex.norm_real, hnexp w]
    rw [this]
    exact exp_supp_bound g L hLnonneg hsupp_g (σ - 1/2) K E hKnonneg hσc hEdef.ge w
  have hh2_bd : ∀ w, ‖h2 w‖ ≤ E * ψ w := by
    intro w
    have hnorm2 : ‖h2 w‖ ≤ ψ w * Real.exp ((σ - 1/2) * w) := by
      simp only [hh2, norm_mul, hnexp w]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have nA := Complex.norm_real (deriv (deriv g) w)
      have nB := Complex.norm_real (deriv g w)
      have nG := Complex.norm_real (g w)
      have hcnn : 0 ≤ ‖c‖ := norm_nonneg _
      show ‖(((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
          c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖
          ≤ ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖
      calc ‖(((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)) +
              c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖
          ≤ ‖((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)‖ +
              ‖c * (((deriv g w : ℝ) : ℂ) + c * (g w : ℂ))‖ := norm_add_le _ _
        _ ≤ (‖deriv (deriv g) w‖ + ‖c‖ * ‖deriv g w‖) +
              ‖c‖ * (‖deriv g w‖ + ‖c‖ * ‖g w‖) := by
            apply add_le_add
            · calc ‖((deriv (deriv g) w : ℝ) : ℂ) + c * ((deriv g w : ℝ) : ℂ)‖
                  ≤ ‖((deriv (deriv g) w : ℝ) : ℂ)‖ + ‖c * ((deriv g w : ℝ) : ℂ)‖ :=
                    norm_add_le _ _
                _ = ‖deriv (deriv g) w‖ + ‖c‖ * ‖deriv g w‖ := by rw [norm_mul, nA, nB]
            · rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ hcnn
              calc ‖((deriv g w : ℝ) : ℂ) + c * (g w : ℂ)‖
                  ≤ ‖((deriv g w : ℝ) : ℂ)‖ + ‖c * (g w : ℂ)‖ := norm_add_le _ _
                _ = ‖deriv g w‖ + ‖c‖ * ‖g w‖ := by rw [norm_mul, nB, nG]
        _ = ‖deriv (deriv g) w‖ + 2 * (‖c‖ * ‖deriv g w‖) + (‖c‖ * ‖c‖) * ‖g w‖ := by ring
        _ ≤ ‖deriv (deriv g) w‖ + 2 * (K * ‖deriv g w‖) + (K * K) * ‖g w‖ := by
            gcongr
        _ = ‖deriv (deriv g) w‖ + 2 * K * ‖deriv g w‖ + K ^ 2 * ‖g w‖ := by ring
    refine le_trans hnorm2 ?_
    have e := exp_supp_bound ψ L hLnonneg hsupp_ψ (σ - 1/2) K E hKnonneg hσc hEdef.ge w
    rwa [Real.norm_of_nonneg (hψnonneg w)] at e
  -- Integral domination.
  have int_h_le : (∫ w, ‖h w‖) ≤ E * ∫ w, ‖g w‖ := by
    have hb : (∫ w, ‖h w‖) ≤ ∫ w, E * ‖g w‖ := by
      apply integral_mono_of_nonneg
      · filter_upwards with w using norm_nonneg _
      · exact hint_gn.const_mul E
      · filter_upwards with w using hh_bd w
    rwa [integral_const_mul] at hb
  have int_h2_le : (∫ w, ‖h2 w‖) ≤ E * ∫ w, ψ w := by
    have hb : (∫ w, ‖h2 w‖) ≤ ∫ w, E * ψ w := by
      apply integral_mono_of_nonneg
      · filter_upwards with w using norm_nonneg _
      · exact hint_ψ.const_mul E
      · filter_upwards with w using hh2_bd w
    rwa [integral_const_mul] at hb
  -- Assemble.
  rw [hmw]
  refine le_trans
    (osc_decay_C2 h h1 h2 hh_cont hh1_cont hh2_cont hh_cs hh1_cs hh2_cs hderiv_h hderiv_h1 τ) ?_
  gcongr

/-! ## Stage 2a — horizontal segments die (landed 2026-07-05) -/

open RiemannHypothesis MeasureTheory Filter
open RiemannHypothesis.ExplicitFormulaWindows

/-- **W3 stage 2a — horizontal segments die**: the window transform's
integral along the horizontal segment [a,b] at height T decays like
T⁻². Every rectangle-contour argument's edge estimate, in one lemma. -/
lemma mellinWindow_horizontal_bound (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (a b : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ, ∀ T : ℝ,
      ‖∫ σ in a..b, mellinWindow g ((σ : ℂ) + (T : ℂ) * Complex.I)‖
        ≤ C / (1 + T^2) := by
  obtain ⟨C₀, hC₀⟩ := mellinWindow_decay_uniform x hx g hg a b
  refine ⟨(b - a) * C₀, fun T => ?_⟩
  have hpt : ∀ σ ∈ Set.uIoc a b,
      ‖mellinWindow g ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C₀ / (1 + T^2) := by
    intro σ hσ
    rw [Set.uIoc_of_le hab] at hσ
    exact hC₀ σ (Set.Ioc_subset_Icc_self hσ) T
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)] at hbound
  calc ‖∫ σ in a..b, mellinWindow g ((σ : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ (C₀ / (1 + T^2)) * (b - a) := hbound
    _ = (b - a) * C₀ / (1 + T^2) := by ring

/-! ## Brick A — entire-ness of the window transform (landed 2026-07-05)

`mellinWindow g` is genuinely entire: differentiation under the integral sign
(Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`Mathlib.Analysis.Calculus.ParametricIntegral`), dominated on any unit ball
around a point `s₀` by the compact-support envelope `E · ‖φ‖` with
`φ w := w · g w` — one derivative up from the `exp_supp_bound` envelope
machinery stage 1/1b above already use (`E = exp(K·L)`, `K` a bound on
`|Re s − 1/2|` over the ball, `L` the window's support radius).

Corpus search (rebuild rule): the vendored Sphere-Packing-Lean corpus has no
parametric-integral / holomorphic-under-the-integral-sign content — searched
`hasDerivAt_integral`, `dominated`, `ParametricIntegral`, `logDeriv`,
`Gammaℝ`, `digamma`, all absent (Mellin/Hecke/Petersson/digamma territory is
Mathlib-only, per the `ArchKernel.lean`/`ArchIntegrability.lean` audits
already on record). This layer stands on Mathlib's
`Mathlib.Analysis.Calculus.ParametricIntegral`
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`),
`Mathlib.Analysis.Complex.CauchyIntegral` (`DifferentiableOn.analyticOnNhd`),
`Mathlib.Analysis.Calculus.FDeriv.Analytic` (`AnalyticOnNhd.deriv`), and the
in-project `RiemannHypothesis.ArchWeld` (`differentiableAt_Gammaℝ`) plus
`Mathlib.Analysis.SpecialFunctions.Gamma.Deligne`
(`Complex.Gammaℝ_ne_zero_of_re_pos`). -/

/-- **Brick A1**: the window transform `mellinWindow g` is entire in `ρ`. -/
theorem mellinWindow_differentiable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Differentiable ℂ (mellinWindow g) := by
  have hg_cont : Continuous g := hg.smooth.continuous
  set L : ℝ := Real.log x / 2 with hLdef
  have hLnonneg : 0 ≤ L := by
    have : 0 ≤ Real.log x := Real.log_nonneg hx.le
    rw [hLdef]; linarith
  have hsupp_g : ∀ w, L < |w| → g w = 0 := hg.support
  intro s₀
  set F : ℂ → ℝ → ℂ := fun s w => (g w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ)) with hFdef
  set F' : ℂ → ℝ → ℂ := fun s w => (g w : ℂ) * (w : ℂ) * Complex.exp ((s - 1 / 2) * (w : ℂ))
    with hF'def
  set φ : ℝ → ℝ := fun w => w * g w with hφdef
  have hsupp_φ : ∀ w, L < |w| → φ w = 0 := by
    intro w hw; rw [hφdef]; simp [hsupp_g w hw]
  have hφcont : Continuous φ := by rw [hφdef]; exact continuous_id.mul hg_cont
  have hφcs : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    exact abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) (hsupp_φ w h))
  have hFcont : ∀ s : ℂ, Continuous (F s) := by
    intro s
    rw [hFdef]
    exact (Complex.continuous_ofReal.comp hg_cont).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF'cont : ∀ s : ℂ, Continuous (F' s) := by
    intro s
    rw [hF'def]
    exact ((Complex.continuous_ofReal.comp hg_cont).mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hFs0_cs : HasCompactSupport (F s₀) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-L) L) isCompact_Icc
    intro w hw
    rw [Set.mem_Icc]
    refine abs_le.mp (not_lt.mp fun h => (Function.mem_support.mp hw) ?_)
    rw [hFdef]; simp [hsupp_g w h]
  have hF_int : Integrable (F s₀) := (hFcont s₀).integrable_of_hasCompactSupport hFs0_cs
  have hF_meas : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall (fun s => (hFcont s).aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := (hF'cont s₀).aestronglyMeasurable
  have hFnorm : ∀ (s : ℂ) (w : ℝ), ‖F' s w‖ = ‖φ w‖ * Real.exp ((s.re - 1 / 2) * w) := by
    intro s w
    have hre : ((s - 1 / 2) * (w : ℂ)).re = (s.re - 1 / 2) * w := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [hF'def, hφdef]
    simp only
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp, hre, norm_mul]
    ring
  set K : ℝ := 1 + |s₀.re - 1 / 2| with hKdef
  have hKnonneg : 0 ≤ K := by rw [hKdef]; positivity
  set E : ℝ := Real.exp (K * L) with hEdef
  have hbound_integrable : Integrable (fun w => E * ‖φ w‖) :=
    (hφcont.norm.integrable_of_hasCompactSupport hφcs.norm).const_mul E
  have hcbound : ∀ s : ℂ, ‖s - s₀‖ < 1 → |s.re - 1 / 2| ≤ K := by
    intro s hs
    have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      have := Complex.abs_re_le_norm (s - s₀); simpa [Complex.sub_re] using this
    rw [hKdef]
    calc |s.re - 1 / 2| = |(s.re - s₀.re) + (s₀.re - 1 / 2)| := by ring_nf
      _ ≤ |s.re - s₀.re| + |s₀.re - 1 / 2| := by
          have := norm_add_le (s.re - s₀.re) (s₀.re - 1 / 2)
          simpa [Real.norm_eq_abs] using this
      _ ≤ 1 + |s₀.re - 1 / 2| := by linarith
  have hbound : ∀ᵐ w : ℝ, ∀ s ∈ Metric.ball s₀ (1 : ℝ), ‖F' s w‖ ≤ E * ‖φ w‖ := by
    apply Filter.Eventually.of_forall
    intro w s hs
    have hcw : |s.re - 1 / 2| ≤ K := by
      apply hcbound s
      rwa [Metric.mem_ball, dist_eq_norm] at hs
    have hb := exp_supp_bound φ L hLnonneg hsupp_φ (s.re - 1 / 2) K E hKnonneg hcw hEdef.ge w
    calc ‖F' s w‖ = ‖φ w‖ * Real.exp ((s.re - 1 / 2) * w) := hFnorm s w
      _ ≤ E * ‖φ w‖ := hb
  have hderiv_all : ∀ (w : ℝ) (s : ℂ), HasDerivAt (fun s : ℂ => F s w) (F' s w) s := by
    intro w s
    have h1 : HasDerivAt (fun s : ℂ => (s - 1 / 2) * (w : ℂ)) (w : ℂ) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).mul_const (w : ℂ)
    have h3 := (h1.cexp).const_mul ((g w : ℝ) : ℂ)
    rw [hFdef, hF'def]
    exact h3.congr_deriv (by ring)
  have hd : Metric.ball s₀ (1 : ℝ) ∈ nhds s₀ := Metric.ball_mem_nhds s₀ one_pos
  obtain ⟨_, hHasDerivAt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hd hF_meas hF_int hF'_meas hbound hbound_integrable
    (Filter.Eventually.of_forall (fun w s _ => hderiv_all w s))
  have hmw_eq : mellinWindow g = fun n => ∫ w : ℝ, F n w := by
    funext n; unfold mellinWindow; rw [hFdef]
  rw [hmw_eq]
  exact hHasDerivAt.differentiableAt

/-- **Brick A2**: `(mellinWindow g)² · logDeriv Gammaℝ` is differentiable at
every `s` with `Re s > 0` — `Gammaℝ` is analytic and nonvanishing there
(`ArchWeld.differentiableAt_Gammaℝ`, `Complex.Gammaℝ_ne_zero_of_re_pos`), so
`logDeriv Gammaℝ` is too (analyticity of `deriv` via `AnalyticOnNhd.deriv`),
and `mellinWindow g` is entire by Brick A1. -/
theorem mellinWindow_mul_logDeriv_Gammaℝ_differentiableAt
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s => (mellinWindow g s) ^ 2 * logDeriv Complex.Gammaℝ s) s := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiffOn : DifferentiableOn ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    fun z hz => (RiemannHypothesis.ArchWeld.differentiableAt_Gammaℝ hz).differentiableWithinAt
  have hAnalytic : AnalyticOnNhd ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    hDiffOn.analyticOnNhd hOpen
  have hAnalyticDeriv : AnalyticOnNhd ℂ (deriv Complex.Gammaℝ) {z : ℂ | 0 < z.re} :=
    hAnalytic.deriv
  have hGdiff : DifferentiableAt ℂ Complex.Gammaℝ s :=
    RiemannHypothesis.ArchWeld.differentiableAt_Gammaℝ hs
  have hderivGdiff : DifferentiableAt ℂ (deriv Complex.Gammaℝ) s :=
    (hAnalyticDeriv s hs).differentiableAt
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hlogDerivDiff : DifferentiableAt ℂ (logDeriv Complex.Gammaℝ) s :=
    hderivGdiff.div hGdiff hGne
  have hmwDiff : DifferentiableAt ℂ (mellinWindow g) s :=
    mellinWindow_differentiable x hx g hg s
  exact (hmwDiff.pow 2).mul hlogDerivDiff

/-! ## Brick B, helper — linear growth of digamma on the strip `1/4 ≤ Re z ≤ 1`
(landed 2026-07-05)

Built on `ArchKernel.digamma_eq_neg_gamma_add_tail_series` (Euler's series,
PROVED there pure trio): `ψ(z) = −γ + Σ_{n≥0}(1/(n+1) − 1/(z+n))`, each term
`= (z−1)/((n+1)(z+n))`. On the strip, `‖z+n‖ ≥ n+1/4` and `‖z−1‖ ≤ 2+|Im z|`,
giving a termwise `1/(n+1)²`-summable envelope — the same trigamma-series
technique `archKernel_growth` uses on the fixed critical line (there squared
against `τ²`), here read off a whole strip and kept genuinely LINEAR in
`|Im z|` (not squared), which is what `logDeriv_Gammaℝ_growth` below needs.

Corpus search (rebuild rule): no digamma/Mellin content in the vendored
Sphere-Packing-Lean corpus (confirmed absent — package-wide grep, recorded in
`ArchKernel.lean`'s own audit and `ArchIntegrability.lean`'s header); this
lemma stands on Mathlib's `Complex.digamma` alone plus the in-project
`RiemannHypothesis.ArchKernel.digamma_eq_neg_gamma_add_tail_series`. -/
private lemma digamma_strip_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ 1 →
      ‖Complex.digamma z‖ ≤ C * (1 + |z.im|) := by
  classical
  have hS_summable : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (4 : ℝ)
  set S : ℝ := ∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun n => by positivity)
  set C : ℝ := |Real.eulerMascheroniConstant| + 12 * S + 1 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro z hz1 hz2
  have hzre_pos : 0 < z.re := by linarith
  -- termwise algebra: `(n+1)⁻¹ - (z+n)⁻¹ = (z-1)/((n+1)(z+n))`
  have hterm_eq : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹
      = (z - 1) / (((n : ℂ) + 1) * (z + (n : ℂ))) := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by
      have hnorm : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact norm_pos_iff.mp (by rw [hnorm]; positivity)
    have hzn : (z + (n : ℂ)) ≠ 0 := by
      intro h
      have hre : (z + (n : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hre
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    field_simp
    ring
  -- the two strip-envelope facts
  have hlow : ∀ n : ℕ, ((n : ℝ) + 1 / 4) ≤ ‖z + (n : ℂ)‖ := by
    intro n
    have h := Complex.re_le_norm (z + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hhigh : ‖z - 1‖ ≤ 2 + |z.im| := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
      conv_lhs => rw [← Complex.re_add_im z]
      calc ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖
          ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : |z.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ = ‖z + (-1 : ℂ)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by norm_num
    linarith
  -- the termwise bound `‖term n‖ ≤ (2+|Im z|)·(4/(n+1)²)`
  have hterm_bound : ∀ n : ℕ,
      ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖ ≤ (2 + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [hterm_eq n, norm_div, norm_mul]
    have hn1eq : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hzn_pos : (0 : ℝ) < ‖z + (n : ℂ)‖ := lt_of_lt_of_le (by positivity) (hlow n)
    rw [hn1eq, show (2 + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2)
        = ((2 + |z.im|) * 4) / ((n : ℝ) + 1) ^ 2 from by ring,
      div_le_div_iff₀ (mul_pos (by positivity) hzn_pos) (by positivity)]
    have h3 : ((n : ℝ) + 1) / 4 ≤ (n : ℝ) + 1 / 4 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 4) ≤ ((n : ℝ) + 1) * ‖z + (n : ℂ)‖ :=
      le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left (hlow n) (by positivity))
    have h5 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (((n : ℝ) + 1) * ‖z + (n : ℂ)‖) := by nlinarith [h4]
    have h6 : ‖z - 1‖ * ((n : ℝ) + 1) ^ 2 ≤ (2 + |z.im|) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hhigh (by positivity)
    nlinarith [h5, h6, hhigh, abs_nonneg z.im, sq_nonneg ((n : ℝ) + 1)]
  have hsummable_terms : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm_bound
      (hS_summable.mul_left (2 + |z.im|))
  have hsum_le : (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖) ≤ (2 + |z.im|) * S := by
    calc (∑' n : ℕ, ‖((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹‖)
        ≤ ∑' n : ℕ, (2 + |z.im|) * (4 / ((n : ℝ) + 1) ^ 2) :=
          hsummable_terms.tsum_le_tsum hterm_bound (hS_summable.mul_left (2 + |z.im|))
      _ = (2 + |z.im|) * S := tsum_mul_left
  have hdig_eq := RiemannHypothesis.ArchKernel.digamma_eq_neg_gamma_add_tail_series hzre_pos
  rw [hdig_eq]
  have h1 : ‖(-(Real.eulerMascheroniConstant : ℂ))‖ = |Real.eulerMascheroniConstant| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ ≤ (2 + |z.im|) * S :=
    le_trans (norm_tsum_le_tsum_norm hsummable_terms) hsum_le
  have hC1 : |Real.eulerMascheroniConstant| + 2 * S ≤ C := by rw [hCdef]; linarith
  have hC2 : S ≤ C := by rw [hCdef]; linarith [abs_nonneg Real.eulerMascheroniConstant]
  have hmul : S * |z.im| ≤ C * |z.im| := mul_le_mul_of_nonneg_right hC2 (abs_nonneg z.im)
  calc ‖(-(Real.eulerMascheroniConstant : ℂ)) + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖
      ≤ ‖(-(Real.eulerMascheroniConstant : ℂ))‖
        + ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + (n : ℂ))⁻¹)‖ := norm_add_le _ _
    _ ≤ |Real.eulerMascheroniConstant| + (2 + |z.im|) * S := by rw [h1]; linarith [h2]
    _ = (|Real.eulerMascheroniConstant| + 2 * S) + S * |z.im| := by ring
    _ ≤ C * (1 + |z.im|) := by nlinarith [hC1, hmul]

/-! ## Brick B — linear growth of the Γ-factor's log-derivative on the strip
`1/2 ≤ Re s ≤ 2` (landed 2026-07-05)

`logDeriv Gammaℝ s = −(log π)/2 + ψ(s/2)/2` for `Re s > 0`
(`ArchWeld.logDeriv_Gammaℝ`) composed with `digamma_strip_growth` above at
`z = s/2` (which lands in `[1/4, 1]` exactly when `Re s ∈ [1/2, 2]`, and
`Im(s/2) = τ/2`). Consumers pair this against `mellinWindow_decay`'s
`C/(1+τ²)` square to get a product decaying like `1/(1+τ²)` —
`LineShift.lineShift_of_differentiable`'s hypothesis shape. -/
theorem logDeriv_Gammaℝ_growth : ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
    ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := digamma_strip_growth
  have hlogpi_nonneg : 0 ≤ Real.log Real.pi :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine ⟨Real.log Real.pi / 2 + C₀ / 2, by positivity, ?_⟩
  intro σ τ hσ1 hσ2
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = τ := by rw [hsdef]; simp
  have hsre_pos : 0 < s.re := by rw [hsre]; linarith
  have heq := RiemannHypothesis.ArchWeld.logDeriv_Gammaℝ hsre_pos
  have hzre1 : (1 : ℝ) / 4 ≤ (s / 2).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzre2 : (s / 2).re ≤ 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, hsre]; linarith
  have hzim : (s / 2).im = τ / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, hsim]
  have hdig := hC₀ (s / 2) hzre1 hzre2
  rw [hzim] at hdig
  have h1 : ‖(-(Real.log Real.pi : ℂ)) / 2‖ = Real.log Real.pi / 2 := by
    rw [show (-(Real.log Real.pi : ℂ)) / 2 = (((-(Real.log Real.pi) / 2 : ℝ)) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_of_nonpos (by linarith)]
    ring
  have h2 : ‖Complex.digamma (s / 2) / 2‖ ≤ (C₀ * (1 + |τ / 2|)) / 2 := by
    rw [norm_div]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hn2]
    exact div_le_div_of_nonneg_right hdig (by norm_num)
  have h3 : |τ / 2| ≤ |τ| := by
    rw [abs_div, show |(2 : ℝ)| = 2 from by norm_num]
    linarith [abs_nonneg τ]
  calc ‖logDeriv Complex.Gammaℝ s‖
      = ‖(-(Real.log Real.pi : ℂ)) / 2 + Complex.digamma (s / 2) / 2‖ := by rw [heq]
    _ ≤ ‖(-(Real.log Real.pi : ℂ)) / 2‖ + ‖Complex.digamma (s / 2) / 2‖ := norm_add_le _ _
    _ ≤ Real.log Real.pi / 2 + (C₀ * (1 + |τ / 2|)) / 2 := by rw [h1]; linarith [h2]
    _ ≤ (Real.log Real.pi / 2 + C₀ / 2) * (1 + |τ|) := by nlinarith [h3, hC₀0, abs_nonneg τ]

end RiemannHypothesis.GuinandWeil
