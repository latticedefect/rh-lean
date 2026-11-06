-- VENDORED from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants): the module laid out at Gate A as Plans.Nov05.Wire, minus the
-- declarations frozen in ['Def_RH_LineCount_Wire'], namespaces {'RH.Plans.Hammer.NaturalOfMeasure': 'RH.NaturalOfMeasure', 'RH.Plans.Hammer.HodgeOfDensity': 'RH.HodgeOfDensity', 'RH.Plans.Hammer.DLadderMap': 'RH.DLadderMap'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit39. Do not edit; regenerate.
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Mathlib.Analysis.Normed.Group.Tannery
import Definitions.Def_RH_Thesis_Hadamard
import Theorems.Thm_RH_Thesis_Xi_xi_conj
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Mathlib.Analysis.Calculus.Deriv.Star
import Theorems.Thm_RH_Thesis_Xi_xiZeros_summable_divisor_inv_sq
import Theorems.Thm_RH_Thesis_Xi_logDeriv_xi_eq_add_tsum
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Theorems.Thm_RH_Hardy_hardy_xiLine
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Mathlib.LinearAlgebra.Projection
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_LineCount_Wire

-- Intake (not built), 2026-11-05 (Tom: "be a little more solution oriented"): the wiring of the Poisson boundary
-- measure of ξ′/ξ into the natural Hodge realisation. This file = the tied line count (Tie.lean: XiReflect copy,
-- PoissonCount, LineCount, the tie) + the hammer NaturalOfMeasure (verbatim) + the wiring. Headline:
-- `RH.Wire.riemannHypothesis_of_weil_eq_onLine_vendored` (RH from W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)², the one open slot).
-- All pure trio, no so-rry.


/-! # The zeros of ξ are symmetric with multiplicity under `ρ ↦ 1 − ρ̄` -/

open RH.Thesis RH.Thesis.Xi Complex Filter Topology

lemma xi_one_sub' (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma xi_reflect_vendored (w : ℂ) : xi w = starRingEnd ℂ (xi (1 - starRingEnd ℂ w)) := by
  rw [xi_one_sub', xi_conj, Complex.conj_conj]

/-- The reflected cofactor is analytic. -/
lemma analyticAt_reflect_vendored {g : ℂ → ℂ} {u : ℂ} (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun w => starRingEnd ℂ (g (1 - starRingEnd ℂ w))) (1 - starRingEnd ℂ u) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ g) u hg
  have hdiff : DifferentiableOn ℂ (fun w => starRingEnd ℂ (g (1 - starRingEnd ℂ w)))
      (Metric.ball (1 - starRingEnd ℂ u) r) := by
    intro w hw
    have hw' : 1 - starRingEnd ℂ w ∈ Metric.ball u r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have : 1 - starRingEnd ℂ w - u = -starRingEnd ℂ (w - (1 - starRingEnd ℂ u)) := by
        simp [map_sub]; ring
      rw [this, norm_neg, Complex.norm_conj]; exact hw
    have hgd := ((hball hw').differentiableAt).hasDerivAt
    have hc := hgd.conj_conj
    have hp : starRingEnd ℂ (1 - starRingEnd ℂ w) = 1 - w := by simp
    rw [hp] at hc
    have hlin : HasDerivAt (fun z : ℂ => 1 - z) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub 1
    have hcomp := hc.comp w hlin
    have hfun : (fun w => starRingEnd ℂ (g (1 - starRingEnd ℂ w)))
        = (⇑(starRingEnd ℂ) ∘ g ∘ ⇑(starRingEnd ℂ)) ∘ (fun z : ℂ => 1 - z) := by
      funext z; simp [map_sub]
    rw [hfun]
    exact hcomp.differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (Metric.ball_mem_nhds _ hr)


lemma xi_analyticAt_vendored (z : ℂ) : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z

lemma xi_not_eventually_zero_vendored (u : ℂ) : ¬ ∀ᶠ z in 𝓝 u, xi z = 0 := by
  intro hev
  have hzero := (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ u) hev
  have := hzero (Set.mem_univ 0)
  simp [xi] at this

lemma xi_meromorphicOn_vendored : MeromorphicOn xi Set.univ :=
  fun z _ => (xi_analyticAt_vendored z).meromorphicAt

/-- **Multiplicities are symmetric**: `xiDivisor (1 − ρ̄) = xiDivisor ρ`. -/
theorem xiDivisor_reflect_vendored (u : ℂ) : xiDivisor (1 - starRingEnd ℂ u) = xiDivisor u := by
  obtain ⟨n, g, hg, hgu, heq⟩ :=
    (xi_analyticAt_vendored u).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (xi_not_eventually_zero_vendored u)
  set v := 1 - starRingEnd ℂ u
  set h : ℂ → ℂ := fun w => (-1) ^ n * starRingEnd ℂ (g (1 - starRingEnd ℂ w))
  have hh : AnalyticAt ℂ h v := analyticAt_const.mul (analyticAt_reflect_vendored hg)
  have hhv : h v ≠ 0 := by
    simp only [h, v, map_sub, map_one, Complex.conj_conj, sub_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((map_ne_zero _).mpr hgu)
  have ht : Tendsto (fun w : ℂ => 1 - starRingEnd ℂ w) (𝓝 v) (𝓝 u) := by
    have : Continuous (fun w : ℂ => 1 - starRingEnd ℂ w) := continuous_const.sub Complex.continuous_conj
    simpa [v] using this.tendsto v
  have heqv : ∀ᶠ w in 𝓝 v, xi w = (w - v) ^ n • h w := by
    filter_upwards [ht.eventually heq] with w hw
    rw [xi_reflect_vendored w, hw]
    simp only [smul_eq_mul, map_mul, map_pow, h]
    have e : starRingEnd ℂ (1 - starRingEnd ℂ w - u) = -(w - v) := by
      simp only [v, map_sub, map_one, Complex.conj_conj]; ring
    rw [e, neg_pow]; ring
  have hord : ∀ x (k : ℂ → ℂ), AnalyticAt ℂ k x → k x ≠ 0 → (∀ᶠ z in 𝓝 x, xi z = (z - x) ^ n • k z) →
      meromorphicOrderAt xi x = (n : ℤ) := by
    intro x k hk hkx hev
    rw [meromorphicOrderAt_eq_int_iff (xi_analyticAt_vendored x).meromorphicAt]
    exact ⟨k, hk, hkx, (eventually_nhdsWithin_of_eventually_nhds hev).mono fun z hz => by rw [hz, zpow_natCast]⟩
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply xi_meromorphicOn_vendored (Set.mem_univ _),
    MeromorphicOn.divisor_apply xi_meromorphicOn_vendored (Set.mem_univ _), hord v h hh hhv heqv, hord u g hg hgu heq]


lemma xiDivisor_pos_vendored {u : ℂ} (hu : xi u = 0) : 1 ≤ xiDivisor u := by
  obtain ⟨n, g, hg, hgu, heq⟩ :=
    (xi_analyticAt_vendored u).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (xi_not_eventually_zero_vendored u)
  have hn : n ≠ 0 := by
    rintro rfl; have := heq.self_of_nhds; simp at this; exact hgu (this ▸ hu)
  have hord : meromorphicOrderAt xi u = (n : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (xi_analyticAt_vendored u).meromorphicAt]
    exact ⟨g, hg, hgu, (eventually_nhdsWithin_of_eventually_nhds heq).mono fun z hz => by rw [hz, zpow_natCast]⟩
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply xi_meromorphicOn_vendored (Set.mem_univ _), hord]
  simp only [WithTop.untop₀_coe]; omega

lemma xiZeros_summable_inv_sq' : Summable (fun u : XiZeros => 1 / ‖u.val‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_) RH.Thesis.Xi.xiZeros_summable_divisor_inv_sq
  have h1 : (1 : ℝ) ≤ xiDivisor u.val := by exact_mod_cast xiDivisor_pos_vendored u.2
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- For every `c`, `Σ 1/‖c − ρ‖²` and `Σ m_ρ/‖c − ρ‖²` converge (away from zeros at `c`, finitely many terms are big). -/
lemma xiZeros_summable_shift_vendored (c : ℂ) :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℝ) / ‖c - u.val‖ ^ 2) := by
  have hS := RH.Thesis.Xi.xiZeros_summable_divisor_inv_sq
  refine Summable.of_norm_bounded_eventually (hS.mul_left 4) ?_
  have hfin : Set.Finite {u : XiZeros | ‖u.val‖ < 2 * ‖c‖} := by
    have ht := xiZeros_summable_inv_sq'.tendsto_cofinite_zero
    have hpos : (0:ℝ) < 1 / (2 * ‖c‖ + 1) ^ 2 := by positivity
    have := ht.eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun u hu => ?_
    simp only [Set.mem_setOf_eq, not_lt] at hu ⊢
    have hu0 : 0 < ‖u.val‖ := by
      rw [norm_pos_iff]; intro h0; have := u.2; rw [h0] at this; simp [xi] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg c]
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun u hu => ?_
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hlt
  push_neg at hlt
  apply hu
  have hm : (0:ℝ) ≤ xiDivisor u.val := by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos_vendored u.2))
  have hu0 : 0 < ‖u.val‖ := by
    rw [norm_pos_iff]; intro h0; have := u.2; rw [h0] at this; simp [xi] at this
  have hd : ‖u.val‖ / 2 ≤ ‖c - u.val‖ := by
    have := norm_sub_norm_le u.val c; rw [norm_sub_rev] at this; linarith
  have hd0 : 0 < ‖c - u.val‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  rw [show 4 * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) * ‖c - u.val‖ ^ 2
      = (xiDivisor u.val : ℝ) * (4 * ‖c - u.val‖ ^ 2 / ‖u.val‖ ^ 2) by field_simp]
  have : 1 ≤ 4 * ‖c - u.val‖ ^ 2 / ‖u.val‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith


lemma deriv_xi_one_sub_vendored (s : ℂ) : deriv xi (1 - s) = -deriv xi s := by
  have h : (fun z => xi (1 - z)) = xi := funext xi_one_sub'
  have hd : HasDerivAt (fun z => xi (1 - z)) (deriv xi (1 - s) * (-1)) s := by
    have := (xi_differentiable (1 - s)).hasDerivAt
    exact this.comp s ((hasDerivAt_id s).const_sub 1)
  rw [h] at hd
  have := hd.deriv
  linear_combination this

lemma deriv_xi_conj_vendored (s : ℂ) : deriv xi (starRingEnd ℂ s) = starRingEnd ℂ (deriv xi s) := by
  have h := ((xi_differentiable s).hasDerivAt).conj_conj
  have hfun : (starRingEnd ℂ ∘ xi ∘ starRingEnd ℂ) = xi := by
    funext z; simp only [Function.comp_apply, xi_conj, Complex.conj_conj]
  rw [hfun] at h
  exact h.deriv

/-- **On the critical line, `Re (ξ'/ξ) = 0`**, wherever `ξ ≠ 0`. -/
theorem re_logDeriv_xi_on_line_vendored (t : ℝ) :
    (logDeriv xi (1 / 2 + t * I)).re = 0 := by
  set s : ℂ := 1 / 2 + t * I
  have hcs : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext <;> simp [s]; norm_num
  have h1 : logDeriv xi (1 - s) = -logDeriv xi s := by
    simp only [logDeriv_apply, deriv_xi_one_sub_vendored, xi_one_sub', neg_div]
  have h2 : logDeriv xi (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xi s) := by
    simp only [logDeriv_apply, deriv_xi_conj_vendored, xi_conj, map_div₀]
  rw [hcs, h1] at h2
  have := congrArg Complex.re h2
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith


/-- The zeros are countable. -/
lemma xiZeros_countable_vendored : Countable XiZeros := by
  have hs : Summable (fun u : XiZeros => (⟨1 / ‖u.val‖ ^ 2, by positivity⟩ : NNReal)) :=
    NNReal.summable_coe.mp xiZeros_summable_inv_sq'
  have hc := Summable.countable_support_nnreal _ hs
  have hsub : (Set.univ : Set XiZeros) ⊆
      Function.support (fun u : XiZeros => (⟨1 / ‖u.val‖ ^ 2, by positivity⟩ : NNReal)) := by
    intro u _
    rw [Function.mem_support]
    intro h
    have h1 := congrArg NNReal.toReal h
    change (1 / ‖u.val‖ ^ 2 : ℝ) = (0 : NNReal) at h1
    rw [NNReal.coe_zero, one_div, inv_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
    have := u.2; rw [h1] at this; simp [xi] at this
  exact Set.countable_univ_iff.mp (hc.mono hsub)

/-- Some point of the critical line is not a zero. -/
lemma exists_line_nonzero_vendored : ∃ t : ℝ, xi (1 / 2 + t * I) ≠ 0 := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective (fun t : ℝ => (⟨1 / 2 + t * I, h t⟩ : XiZeros)) := by
    intro a b hab
    have := congrArg (fun u : XiZeros => (u.val).im) hab
    simpa using this
  have : Countable ℝ := @Function.Injective.countable _ _ xiZeros_countable_vendored _ hinj
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)


/-- The reflection `ρ ↦ 1 − ρ̄` of the zero set. -/
noncomputable def reflZ : XiZeros ≃ XiZeros where
  toFun u := ⟨1 - starRingEnd ℂ u.val, by
    have := xi_reflect_vendored (1 - starRingEnd ℂ u.val)
    simp only [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at this
    rw [this, u.2, map_zero]⟩
  invFun u := ⟨1 - starRingEnd ℂ u.val, by
    have := xi_reflect_vendored (1 - starRingEnd ℂ u.val)
    simp only [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at this
    rw [this, u.2, map_zero]⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

lemma zero_re_bounds_vendored (u : XiZeros) : 0 < u.val.re ∧ u.val.re < 1 := by
  obtain ⟨-, h0, h1⟩ := (xi_zero_iff u.val).mp u.2; exact ⟨h0, h1⟩

lemma ne_of_xi_ne_vendored {c : ℂ} (hc : xi c ≠ 0) (u : XiZeros) : c - u.val ≠ 0 := by
  intro h; apply hc; rw [sub_eq_zero.mp h]; exact u.2

lemma zero_ne_zero' (u : XiZeros) : u.val ≠ 0 := by
  intro h0; have := u.2; rw [h0] at this; simp [xi] at this

lemma summable_hadamard_vendored {c : ℂ} (hc : xi c ≠ 0) :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / (c - u.val) + 1 / u.val)) := by
  have h1 := RH.Thesis.Xi.xiZeros_summable_divisor_inv_sq
  have h2 := xiZeros_summable_shift_vendored c
  refine Summable.of_norm_bounded ((h1.add h2).mul_left (‖c‖ / 2)) fun u => ?_
  have hm : (0:ℝ) ≤ xiDivisor u.val := by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos_vendored u.2))
  have hu := zero_ne_zero' u
  have hcu := ne_of_xi_ne_vendored hc u
  have e : 1 / (c - u.val) + 1 / u.val = c / (u.val * (c - u.val)) := by field_simp; ring
  rw [e, norm_mul, norm_div, norm_mul, Complex.norm_intCast, abs_of_nonneg hm]
  have ha : 0 < ‖u.val‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖c - u.val‖ := norm_pos_iff.mpr hcu
  have amgm : 1 / (‖u.val‖ * ‖c - u.val‖) ≤ (1 / ‖u.val‖ ^ 2 + 1 / ‖c - u.val‖ ^ 2) / 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (‖u.val‖ - ‖c - u.val‖), mul_pos ha hb]
  calc (xiDivisor u.val : ℝ) * (‖c‖ / (‖u.val‖ * ‖c - u.val‖))
      = (xiDivisor u.val : ℝ) * ‖c‖ * (1 / (‖u.val‖ * ‖c - u.val‖)) := by ring
    _ ≤ (xiDivisor u.val : ℝ) * ‖c‖ * ((1 / ‖u.val‖ ^ 2 + 1 / ‖c - u.val‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left amgm (by positivity)
    _ = ‖c‖ / 2 * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 + (xiDivisor u.val : ℝ) / ‖c - u.val‖ ^ 2) := by ring

lemma re_inv_sub_vendored (c u : ℂ) (h : c - u ≠ 0) : (1 / (c - u)).re = (c.re - u.re) / ‖c - u‖ ^ 2 := by
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]; simp

/-- **The Poisson formula, unconditional**: `Re (ξ'/ξ)(s) = Σ_ρ m_ρ (σ − β)/|s − ρ|²` wherever `ξ(s) ≠ 0`. -/
theorem re_logDeriv_xi_poisson_vendored {s : ℂ} (hs : xi s ≠ 0) :
    (logDeriv xi s).re = ∑' u : XiZeros, (xiDivisor u.val : ℝ) * ((s.re - u.val.re) / ‖s - u.val‖ ^ 2) := by
  obtain ⟨t₁, ht₁⟩ := exists_line_nonzero_vendored
  set s₁ : ℂ := 1 / 2 + t₁ * I with hs₁def
  obtain ⟨B, hB⟩ := RH.Thesis.Xi.logDeriv_xi_eq_add_tsum
  have hF := summable_hadamard_vendored hs
  have hF₁ := summable_hadamard_vendored ht₁
  have hdiff : logDeriv xi s - logDeriv xi s₁ = ∑' u : XiZeros,
      ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val) + 1 / u.val)) := by
    rw [hB s hs, hB s₁ ht₁, hF.tsum_sub hF₁]; ring
  have hline := re_logDeriv_xi_on_line_vendored t₁
  set A : XiZeros → ℝ := fun u => (xiDivisor u.val : ℝ) * ((s.re - u.val.re) / ‖s - u.val‖ ^ 2)
  set C : XiZeros → ℝ := fun u => (xiDivisor u.val : ℝ) * ((s₁.re - u.val.re) / ‖s₁ - u.val‖ ^ 2)
  have hterm : ∀ u : XiZeros, ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)
      - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val) + 1 / u.val)).re = A u - C u := by
    intro u
    have e : (xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val) + 1 / u.val)
        = (xiDivisor u.val : ℂ) * (1 / (s - u.val)) - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val)) := by ring
    rw [e, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      re_inv_sub_vendored _ _ (ne_of_xi_ne_vendored hs u), re_inv_sub_vendored _ _ (ne_of_xi_ne_vendored ht₁ u)]
    simp only [A, C, zero_mul, sub_zero]
  have hbound : ∀ c : ℂ, Summable (fun u : XiZeros => (xiDivisor u.val : ℝ) * ((c.re - u.val.re) / ‖c - u.val‖ ^ 2)) := by
    intro c
    refine Summable.of_norm_bounded ((xiZeros_summable_shift_vendored c).mul_left (|c.re| + 1)) fun u => ?_
    have hm : (0:ℝ) ≤ xiDivisor u.val := by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos_vendored u.2))
    obtain ⟨hb0, hb1⟩ := zero_re_bounds_vendored u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖c - u.val‖ ^ 2)]
    have : |c.re - u.val.re| ≤ |c.re| + 1 := by
      rw [abs_le]; constructor <;> cases abs_cases c.re <;> linarith
    calc (xiDivisor u.val : ℝ) * (|c.re - u.val.re| / ‖c - u.val‖ ^ 2)
        ≤ (xiDivisor u.val : ℝ) * ((|c.re| + 1) / ‖c - u.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) hm
      _ = (|c.re| + 1) * ((xiDivisor u.val : ℝ) / ‖c - u.val‖ ^ 2) := by ring
  have hA := hbound s
  have hC := hbound s₁
  -- the reflection kills ΣC
  have hC0 : ∑' u, C u = 0 := by
    have hrefl : ∀ u, C (reflZ u) = -C u := by
      intro u
      have hv : (reflZ u).val = 1 - starRingEnd ℂ u.val := rfl
      simp only [C]
      rw [hv, xiDivisor_reflect_vendored]
      have hre1 : (1 - starRingEnd ℂ u.val).re = 1 - u.val.re := by simp
      have hs1 : s₁.re = 1 / 2 := by rw [hs₁def]; simp
      have hn : ‖s₁ - (1 - starRingEnd ℂ u.val)‖ ^ 2 = ‖s₁ - u.val‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hs₁def]
        simp; ring
      rw [hre1, hs1, hn]; ring
    have := (Equiv.tsum_eq reflZ C).symm
    simp only [hrefl, tsum_neg] at this
    linarith
  have hre : (logDeriv xi s).re = ∑' u, (A u - C u) := by
    have h1 := congrArg Complex.re hdiff
    rw [Complex.sub_re, hline, sub_zero] at h1
    rw [h1, Complex.re_tsum (hF.sub hF₁)]
    exact tsum_congr hterm
  rw [hre, hA.tsum_sub hC, hC0, sub_zero]


/-- Near a zero of order `n ≥ 1`, `logDeriv f z = n/(z − ρ) + g'(z)/g(z)` with `g(ρ) ≠ 0`. -/
lemma logDeriv_near_zero_vendored {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (h0 : f ρ = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] ρ, f z ≠ 0 ∧ logDeriv f z = n / (z - ρ) + deriv g z / g z := by
  obtain ⟨n, g, hg, hgρ, heq⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := heq.self_of_nhds; simp at this; exact absurd (this.symm.trans h0) hgρ
    · exact h
  refine ⟨n, hn, g, hg, hgρ, ?_⟩
  have hgev : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 ∧ DifferentiableAt ℂ g z :=
    (hg.continuousAt.eventually_ne hgρ).and (hg.eventually_analyticAt.mono fun z hz => hz.differentiableAt)
  have heq2 := heq.eventually_nhds
  filter_upwards [nhdsWithin_le_nhds (hgev.and heq2), self_mem_nhdsWithin] with z ⟨⟨hgz, hdg⟩, hzz⟩ hzρ
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hfz : f z = (z - ρ) ^ n * g z := by simpa using hzz.self_of_nhds
  have hd : deriv f z = (n * (z - ρ) ^ (n - 1)) * g z + (z - ρ) ^ n * deriv g z := by
    have hh : HasDerivAt (fun w => (w - ρ) ^ n * g w) ((n * (z - ρ) ^ (n - 1)) * g z + (z - ρ) ^ n * deriv g z) z := by
      have h1 : HasDerivAt (fun w => (w - ρ) ^ n) (n * (z - ρ) ^ (n - 1)) z := by
        have := (hasDerivAt_pow n (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)
        simpa [Function.comp_def] using this
      exact h1.mul hdg.hasDerivAt
    have hzz' : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := hzz.mono fun w hw => by simpa using hw
    rw [hzz'.deriv_eq]; exact hh.deriv
  refine ⟨by rw [hfz]; exact mul_ne_zero (pow_ne_zero _ hzρ') hgz, ?_⟩
  rw [logDeriv_apply, hd, hfz]
  have hpow : (z - ρ) ^ n = (z - ρ) * (z - ρ) ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow]
  field_simp



/-- **Approaching a zero from the left, `Re (f'/f) → −∞`.** -/
lemma re_logDeriv_neg_left_vendored {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (h0 : f ρ = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), f (ρ - (ε:ℂ)) ≠ 0 ∧ (logDeriv f (ρ - (ε:ℂ))).re < 0 := by
  obtain ⟨n, hn, g, hg, hgρ, hev⟩ := logDeriv_near_zero_vendored hf h0 hne
  have hcont : ContinuousAt (fun z => deriv g z / g z) ρ := hg.deriv.continuousAt.div hg.continuousAt hgρ
  set M := ‖deriv g ρ / g ρ‖ + 1
  have hM : 0 < M := by positivity
  have hb : ∀ᶠ z in 𝓝 ρ, ‖deriv g z / g z‖ < M :=
    hcont.norm.eventually (gt_mem_nhds (lt_add_one _))
  have ht : Tendsto (fun ε : ℝ => ρ - (ε:ℂ)) (𝓝[>] 0) (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => ρ - (ε:ℂ)) (𝓝 0) (𝓝 (ρ - ((0:ℝ):ℂ))) :=
        (continuous_const.sub Complex.continuous_ofReal).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show ρ - (ε:ℂ) ≠ ρ
      intro h
      have : (ε:ℂ) = 0 := by linear_combination -h
      exact (ne_of_gt (show (0:ℝ) < ε from hε)) (by exact_mod_cast this)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  filter_upwards [ht.eventually hev, ht.eventually (nhdsWithin_le_nhds hb), self_mem_nhdsWithin,
    (Ioo_mem_nhdsGT (div_pos hn0 hM) : Set.Ioo (0:ℝ) (n / M) ∈ 𝓝[>] 0)] with ε ⟨hfz, hld⟩ hbz hε hεM
  refine ⟨hfz, ?_⟩
  rw [hld]
  have hε0 : (0:ℝ) < ε := hε
  have e1 : ((n : ℂ) / (ρ - ε - ρ)) = ((-(n / ε) : ℝ) : ℂ) := by
    rw [show ρ - (ε:ℂ) - ρ = -(ε:ℂ) by ring]; push_cast
    field_simp
  rw [Complex.add_re, e1, Complex.ofReal_re]
  have hre := (Complex.re_le_norm _).trans hbz.le
  have : M < n / ε := by
    rw [lt_div_iff₀ hε0]; have := hεM.2; rw [lt_div_iff₀ hM] at this; linarith
  linarith [Complex.abs_re_le_norm (deriv g (ρ - ε) / g (ρ - ε)), abs_le.mp ((Complex.abs_re_le_norm _).trans hbz.le)]


/-- **Lagarias's criterion, positivity ⟹ RH**: if `Re (ξ'/ξ) ≥ 0` wherever `ξ ≠ 0` on `Re s > ½`, Mathlib's RH holds. -/
theorem riemannHypothesis_of_re_logDeriv_xi_nonneg_vendored
    (h : ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) : _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hnt : IsNontrivialZero s := ⟨hz, by linarith, h1⟩
  have hx : xi s = 0 := (xi_zero_iff s).mpr hnt
  have han : AnalyticAt ℂ xi s := xi_differentiable.analyticAt s
  have hne : ¬ ∀ᶠ z in 𝓝 s, xi z = 0 := by
    intro hev
    have hzero := (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hev
    have := hzero (Set.mem_univ 0); simp [xi] at this
  have hev := re_logDeriv_neg_left_vendored han hx hne
  have hstrip : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 1 / 2 < (s - (ε:ℂ)).re := by
    have : Set.Ioo (0:ℝ) (s.re - 1 / 2) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with ε hε
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hε.2]
  obtain ⟨ε, ⟨hne', hneg⟩, hre⟩ := (hev.and hstrip).exists
  have := h (s - (ε:ℂ)) hre hne'
  linarith


/-- **The edge**: for `Re s ≥ 1`, `Re (ξ'/ξ) ≥ 0`, unconditionally (every zero has `β < 1`). -/
theorem re_logDeriv_xi_nonneg_of_one_le_vendored {s : ℂ} (hs : 1 ≤ s.re) (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_poisson_vendored hx]
  refine tsum_nonneg fun u => mul_nonneg (by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos_vendored u.2)))
    (div_nonneg ?_ (by positivity))
  linarith [(zero_re_bounds_vendored u).2]

/-- **RH ⟹ positivity right of `½`.** -/
theorem re_logDeriv_xi_nonneg_of_rh_vendored (hRH : _root_.RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hx : xi s ≠ 0) :
    0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_poisson_vendored hx]
  refine tsum_nonneg fun u => mul_nonneg (by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos_vendored u.2)))
    (div_nonneg ?_ (by positivity))
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff u.val).mp u.2
  have hhalf : u.val.re = 1 / 2 := by
    refine hRH u.val hz ?_ ?_
    · rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith
    · intro h; rw [h] at h1; simp at h1
  linarith

/-- **Lagarias's criterion, both directions, in Lean**: Mathlib's RH holds iff `Re (ξ'/ξ) ≥ 0` wherever `ξ ≠ 0` on
`Re s > ½`. With `re_logDeriv_xi_on_line_vendored` (`= 0` on the line) and the edge `Re s ≥ 1` (unconditional), RH is the
statement that the region of positivity descends from `1` to `½`. -/
theorem rh_iff_re_logDeriv_xi_nonneg_vendored :
    _root_.RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re :=
  ⟨fun h _ hs hx => re_logDeriv_xi_nonneg_of_rh_vendored h hs hx, riemannHypothesis_of_re_logDeriv_xi_nonneg_vendored⟩


/-- **The strip moves with the zero-free region**: if no zero of `ξ` has `Re ρ > θ`, then `Re (ξ'/ξ) ≥ 0` on `Re s ≥ θ`. -/
theorem re_logDeriv_xi_nonneg_of_zeroFree_vendored {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {s : ℂ} (hs : θ ≤ s.re)
    (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_poisson_vendored hx]
  refine tsum_nonneg fun u => mul_nonneg (by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos_vendored u.2)))
    (div_nonneg ?_ (by positivity))
  linarith [hθ u]

/-- **And conversely**: positivity on `Re s > θ` (`θ ≥ ½`) forces the zero-free region `Re ρ ≤ θ`. -/
theorem zeroFree_of_re_logDeriv_xi_nonneg_vendored {θ : ℝ}
    (h : ∀ s : ℂ, θ < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) (u : XiZeros) : u.val.re ≤ θ := by
  by_contra hlt
  push_neg at hlt
  have hev := re_logDeriv_neg_left_vendored (xi_analyticAt_vendored u.val) u.2 (xi_not_eventually_zero_vendored u.val)
  have hstrip : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), θ < (u.val - (ε:ℂ)).re := by
    have : Set.Ioo (0:ℝ) (u.val.re - θ) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with ε hε
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hε.2]
  obtain ⟨ε, ⟨hne', hneg⟩, hre⟩ := (hev.and hstrip).exists
  linarith [h _ hre hne']


/-! ## The fold door is the strip squeeze, `θ = D/4` -/







/-- **Definite rungs above `D` are the zero-free region above `D/4`.** -/
theorem zeroFree_of_rungs_vendored {D : ℝ} (hD : ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D') (u : XiZeros) :
    u.val.re ≤ D / 4 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff u.val).mp u.2
  have hD' : D < 4 * u.val.re := by linarith
  have h4 : 4 * u.val.re ≤ 4 := by linarith
  apply hD (4 * u.val.re) hD' h4 u.val.im
  have hu : ((4 * u.val.re : ℝ) : ℂ) / 4 + (u.val.im : ℂ) * I = u.val := by
    apply Complex.ext <;> simp
  unfold rungM; rw [hu, hz, zero_mul]

/-- **The fold door, read through the Poisson formula**: if every rung above `D` is definite, then
`Re (ξ'/ξ) ≥ 0` on `Re s ≥ D/4`. As `D` descends from `4` to `2`, the line `D/4` descends from `1` to `½`. -/
theorem re_logDeriv_xi_nonneg_of_rungs_vendored {D : ℝ} (hD : ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D')
    {s : ℂ} (hs : D / 4 ≤ s.re) (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re :=
  re_logDeriv_xi_nonneg_of_zeroFree_vendored (zeroFree_of_rungs_vendored hD) hs hx

/-- **All rungs in `(2, 4]` definite ⟹ RH**, through positivity (`D → 2` is `θ → ½`). -/
theorem riemannHypothesis_of_all_rungs_vendored (hD : ∀ D' : ℝ, 2 < D' → D' ≤ 4 → RungDefinite D') :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_re_logDeriv_xi_nonneg_vendored fun s hs hx =>
    re_logDeriv_xi_nonneg_of_rungs_vendored hD (by linarith) hx


/-- `ζ` has no zero on the line `Re s = 0`. -/
lemma riemannZeta_ne_zero_re_zero_vendored (t : ℝ) : riemannZeta (t * I) ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [riemannZeta_zero]
  set s : ℂ := 1 - t * I
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [s] at this; exact ht this
  have hsn : ∀ n : ℕ, s ≠ -n := by
    intro n h; have := congrArg Complex.re h; simp [s] at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hfe := riemannZeta_one_sub hsn hs1
  rw [show 1 - s = (t : ℂ) * I by simp [s]] at hfe
  rw [hfe]
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s])
  have hg : Gamma s ≠ 0 := Complex.Gamma_ne_zero hsn
  have hc : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    rw [show (Real.pi : ℂ) * s / 2 = Real.pi / 2 - ((Real.pi * t / 2 : ℝ) : ℂ) * I by simp [s]; push_cast; ring,
      Complex.cos_pi_div_two_sub, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    intro h
    have h0 : Real.pi * t / 2 = 0 := Real.sinh_eq_zero.mp (by exact_mod_cast h)
    have := Real.pi_pos
    exact ht (by nlinarith)
  have hp : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg; intro h; exfalso
    have : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact this h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hg) hc) hz


/-- **The top rung is definite, unconditionally.** -/
theorem rungDefinite_four_vendored : RungDefinite 4 := by
  intro t
  unfold rungM
  have e1 : ((4:ℝ) : ℂ) / 4 + t * I = 1 + t * I := by push_cast; ring
  have e2 : (1 + t * I) - ((4:ℝ) : ℂ) / 2 + 1 = t * I := by push_cast; ring
  rw [e1, e2]
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re (by simp)) (riemannZeta_ne_zero_re_zero_vendored t)

/-- **Conversely, a zero-free region above `θ` makes every rung `D ∈ (4θ, 4]` definite.** -/
theorem rungDefinite_of_zeroFree_vendored {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4)
    (hD : 4 * θ < D) : RungDefinite D := by
  intro t
  unfold rungM
  set w : ℂ := (D : ℂ) / 4 + t * I
  have hwre : w.re = D / 4 := by simp [w]
  have hfirst : riemannZeta w ≠ 0 := by
    rcases le_or_gt 1 w.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1
    intro hz
    have hx : xi w = 0 := (xi_zero_iff w).mpr ⟨hz, by rw [hwre]; linarith, h1⟩
    have := hθ ⟨w, hx⟩
    simp only at this; rw [hwre] at this; linarith
  set v : ℂ := w - (D : ℂ) / 2 + 1
  have hvre : v.re = 1 - D / 4 := by simp [v, w]; ring
  have hsecond : riemannZeta v ≠ 0 := by
    rcases eq_or_lt_of_le (show 0 ≤ v.re by rw [hvre]; linarith) with h0 | h0
    · have hv : v = (v.im : ℂ) * I := by apply Complex.ext <;> simp [← h0]
      rw [hv]; exact riemannZeta_ne_zero_re_zero_vendored _
    intro hz
    have hx : xi v = 0 := (xi_zero_iff v).mpr ⟨hz, h0, by rw [hvre]; linarith⟩
    have := hθ (reflZ ⟨v, hx⟩)
    have hr : ((reflZ ⟨v, hx⟩).val).re = 1 - v.re := by
      show (1 - starRingEnd ℂ v).re = 1 - v.re
      simp
    rw [hr, hvre] at this; linarith
  exact mul_ne_zero hfirst hsecond

/-- **The fold door and the zero-free region are the same object**: for `D ∈ (2, 4]`, every rung in `(D, 4]` is definite
iff no zero of `ξ` has `Re ρ > D/4`. -/
theorem rungs_iff_zeroFree_vendored {D : ℝ} (h2 : 2 ≤ D) (h4 : D ≤ 4) :
    (∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D') ↔ ∀ u : XiZeros, u.val.re ≤ D / 4 := by
  constructor
  · exact zeroFree_of_rungs_vendored
  · intro hθ D' hD' h4'
    exact rungDefinite_of_zeroFree_vendored hθ (by linarith) h4' (by linarith)


/-! ## OpenAI's zero-free strip, imported as a named hypothesis

`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (openai-math, `lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean`,
Lean v4.34.1, standard axioms there) states exactly `OAIZeroFree`. It is not built in this repository (toolchain v4.33.1). -/




lemma zeroFree_of_OAI_vendored (h : OAIZeroFree) (u : XiZeros) : u.val.re ≤ 41999 / 48000 := by
  by_contra hlt; push_neg at hlt
  exact h u.val hlt ((xi_zero_iff u.val).mp u.2).1

/-- **With OpenAI's strip: every rung `D ∈ (4·41999/48000, 4]` is definite.** -/
theorem rungs_definite_of_OAI_vendored (h : OAIZeroFree) {D : ℝ} (hD : 4 * (41999 / 48000) < D) (h4 : D ≤ 4) :
    RungDefinite D :=
  rungDefinite_of_zeroFree_vendored (zeroFree_of_OAI_vendored h) (by linarith) h4 hD

/-- **With OpenAI's strip: `Re (ξ'/ξ) ≥ 0` on `Re s ≥ 41999/48000`.** -/
theorem re_logDeriv_xi_nonneg_of_OAI_vendored (h : OAIZeroFree) {s : ℂ} (hs : (41999 / 48000 : ℝ) ≤ s.re)
    (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re :=
  re_logDeriv_xi_nonneg_of_zeroFree_vendored (zeroFree_of_OAI_vendored h) hs hx


/-! ## The collapse ladder: `θ_D = 1 − 1/D` (D = 8: 7/8, OpenAI; D = 4: 3/4, Bridge Step A; D = 2: ½, RH) -/




/-- Each collapse rung gives positivity of `Re (ξ'/ξ)` on `Re s ≥ 1 − 1/D` and definiteness of the fold rungs above `4 − 4/D`. -/
theorem collapseRung_consequences_vendored {D : ℝ} (hD : 2 ≤ D) (h : CollapseRung D) :
    (∀ s : ℂ, 1 - 1 / D ≤ s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) ∧
    (∀ D' : ℝ, 4 - 4 / D < D' → D' ≤ 4 → RungDefinite D') := by
  have hD0 : 0 < D := by linarith
  refine ⟨fun s hs hx => re_logDeriv_xi_nonneg_of_zeroFree_vendored h hs hx, fun D' h1 h4 => ?_⟩
  have h4D : 4 / D ≤ 2 := by rw [div_le_iff₀ hD0]; linarith
  have e : 4 * (1 - 1 / D) = 4 - 4 / D := by ring
  exact rungDefinite_of_zeroFree_vendored h (by linarith) h4 (by rw [e]; exact h1)

/-- **The bottom of the collapse is RH**: the rung `D = 2` is Mathlib's Riemann Hypothesis. -/
theorem riemannHypothesis_of_collapseRung_two_vendored (h : CollapseRung 2) : _root_.RiemannHypothesis := by
  apply riemannHypothesis_of_re_logDeriv_xi_nonneg_vendored
  intro s hs hx
  exact (collapseRung_consequences_vendored (le_refl 2) h).1 s (by norm_num; linarith) hx

/-- OpenAI's strip is (slightly more than) the `D = 8` rung. -/
theorem collapseRung_eight_of_OAI_vendored (h : OAIZeroFree) : CollapseRung 8 := by
  intro u; have := zeroFree_of_OAI_vendored h u; norm_num at this ⊢; linarith


/-! ## On the line: `Ξ(t) = ξ(½ + it)` is real, and its sign changes are zeros on the line -/

/-- **`ξ` is real on the critical line.** -/
theorem xi_line_real_vendored (t : ℝ) : (xi (1 / 2 + t * I)).im = 0 := by
  have h1 : starRingEnd ℂ (1 / 2 + (t : ℂ) * I) = 1 - (1 / 2 + t * I) := by
    apply Complex.ext <;> simp; norm_num
  have h := xi_conj (1 / 2 + t * I)
  rw [h1, xi_one_sub'] at h
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith




lemma xi_line_eq_vendored (t : ℝ) : xi (1 / 2 + t * I) = (XiLine t : ℂ) := by
  apply Complex.ext
  · simp [XiLine]
  · rw [xi_line_real_vendored]; simp

lemma continuous_XiLine_vendored : Continuous XiLine :=
  Complex.continuous_re.comp (xi_differentiable.continuous.comp (by fun_prop))

/-- **A sign change of `Ξ` is a zero of `ζ` on the critical line.** -/
theorem zero_on_line_of_sign_change_vendored {a b : ℝ} (hab : a ≤ b) (hs : XiLine a * XiLine b ≤ 0) :
    ∃ t ∈ Set.Icc a b, xi (1 / 2 + t * I) = 0 ∧ (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by
  have hc : ContinuousOn XiLine (Set.Icc a b) := continuous_XiLine_vendored.continuousOn
  have hz : ∃ t ∈ Set.Icc a b, XiLine t = 0 := by
    have hzero : XiLine a = 0 ∨ XiLine b = 0 → ∃ t ∈ Set.Icc a b, XiLine t = 0 := by
      rintro (h | h)
      · exact ⟨a, ⟨le_rfl, hab⟩, h⟩
      · exact ⟨b, ⟨hab, le_rfl⟩, h⟩
    rcases le_total (XiLine a) 0 with ha | ha
    · rcases le_total 0 (XiLine b) with hb | hb
      · obtain ⟨t, ht, h⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩; exact ⟨t, ht, h⟩
      · exact hzero (mul_eq_zero.mp (le_antisymm hs (mul_nonneg_of_nonpos_of_nonpos ha hb)))
    · rcases le_total (XiLine b) 0 with hb | hb
      · obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hab hc ⟨hb, ha⟩; exact ⟨t, ht, h⟩
      · exact hzero (mul_eq_zero.mp (le_antisymm hs (mul_nonneg ha hb)))
  obtain ⟨t, ht, h0⟩ := hz
  exact ⟨t, ht, by rw [xi_line_eq_vendored, h0]; simp, by simp⟩


/-! ## The on-line count as a Poisson boundary limit

Integrating `re_logDeriv_xi_poisson_vendored` over `τ ∈ [−T, T]` gives, zero by zero, the Cauchy (Poisson) mass
`m_ρ·[arctan((T − γ)/(σ − β)) − arctan((−T − γ)/(σ − β))]`. As `σ → ½⁺` a zero on the line counts `π` (its Cauchy
bump collapses to `π δ_γ`) and an off-line pair `ρ, 1 − ρ̄` cancels: the Poisson sum tends to `π · N₀(T)`. -/




lemma abs_arctan_le'_vendored (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy => by
    have h0 : 0 ≤ Real.arctan y := Real.arctan_nonneg.mpr hy
    have := Real.le_tan h0 (Real.arctan_lt_pi_div_two y)
    rwa [Real.tan_arctan] at this
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]; exact key x hx
  · rw [abs_of_nonpos (Real.arctan_le_zero.mpr hx), abs_of_nonpos hx, ← Real.arctan_neg]
    exact key (-x) (by linarith)

lemma abs_arcW_le_pi_vendored (σ T : ℝ) (u : ℂ) : |arcW σ T u| ≤ Real.pi := by
  unfold arcW
  have := Real.arctan_lt_pi_div_two ((T - u.im) / (σ - u.re))
  have := Real.neg_pi_div_two_lt_arctan ((T - u.im) / (σ - u.re))
  have := Real.arctan_lt_pi_div_two ((-T - u.im) / (σ - u.re))
  have := Real.neg_pi_div_two_lt_arctan ((-T - u.im) / (σ - u.re))
  rw [abs_le]; constructor <;> linarith

/-- Far from the window the mass is small: for `T² < γ²` and `|σ − β| ≤ 1`, `|arcW| ≤ 2T/(γ² − T²)`. -/
lemma abs_arcW_le_far_vendored {σ T : ℝ} (hT : 0 < T) {u : ℂ} (hγ : T ^ 2 < u.im ^ 2) (hw : |σ - u.re| ≤ 1) :
    |arcW σ T u| ≤ 2 * T / (u.im ^ 2 - T ^ 2) := by
  have hD : 0 < u.im ^ 2 - T ^ 2 := by linarith
  set w := σ - u.re
  rcases eq_or_ne w 0 with h0 | h0
  · have : arcW σ T u = 0 := by
      unfold arcW; rw [show σ - u.re = w from rfl, h0, div_zero, div_zero, sub_self]
    rw [this, abs_zero]; exact (div_pos (by linarith) hD).le
  have hxy : (T - u.im) / w * (-((-T - u.im) / w)) < 1 := by
    have : (T - u.im) / w * (-((-T - u.im) / w)) = -(u.im ^ 2 - T ^ 2) / w ^ 2 := by field_simp; ring
    rw [this]
    have : 0 < w ^ 2 := by positivity
    have : -(u.im ^ 2 - T ^ 2) / w ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) this
    linarith
  have heq : arcW σ T u = Real.arctan (2 * T * w / (w ^ 2 + (u.im ^ 2 - T ^ 2))) := by
    unfold arcW
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add hxy]
    congr 1
    have hw2 : w ^ 2 + (u.im ^ 2 - T ^ 2) ≠ 0 := by positivity
    have e1 : (T - u.im) / w + -((-T - u.im) / w) = 2 * T / w := by field_simp; ring
    have e2 : 1 - (T - u.im) / w * -((-T - u.im) / w) = (w ^ 2 + (u.im ^ 2 - T ^ 2)) / w ^ 2 := by
      field_simp; ring
    rw [e1, e2]; field_simp
  rw [heq]
  refine (abs_arctan_le'_vendored _).trans ?_
  have hden : 0 < w ^ 2 + (u.im ^ 2 - T ^ 2) := by positivity
  rw [abs_div, abs_of_pos hden, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * T)]
  rw [div_le_div_iff₀ hden hD]
  have h1 := mul_le_mul_of_nonneg_right hw hD.le
  nlinarith [sq_nonneg w, hT]

/-- **Uniform domination**: for `σ ∈ (½, 1)` and every zero, `|arcW σ T ρ| ≤ C/‖ρ‖²`. -/
lemma abs_arcW_le_inv_sq_vendored {T : ℝ} (hT : 0 < T) {σ : ℝ} (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1) (u : XiZeros) :
    |arcW σ T u.val| ≤ (6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)) / ‖u.val‖ ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := zero_re_bounds_vendored u
  have hn : ‖u.val‖ ^ 2 = u.val.re ^ 2 + u.val.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : 0 < ‖u.val‖ ^ 2 := by have := zero_ne_zero' u; positivity
  have hw : |σ - u.val.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
  set R := 2 * T + 1
  rw [le_div_iff₀ hpos]
  rcases lt_or_ge |u.val.im| R with hR | hR
  · have hb := abs_arcW_le_pi_vendored σ T u.val
    have hγ2 : u.val.im ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR.le 2
    have : ‖u.val‖ ^ 2 ≤ 1 + R ^ 2 := by rw [hn]; nlinarith
    calc |arcW σ T u.val| * ‖u.val‖ ^ 2 ≤ Real.pi * (1 + R ^ 2) :=
          mul_le_mul hb this hpos.le Real.pi_pos.le
      _ ≤ _ := by nlinarith [hT]
  · have hγ2 : R ^ 2 ≤ u.val.im ^ 2 := by
      calc R ^ 2 ≤ |u.val.im| ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
        _ = u.val.im ^ 2 := sq_abs _
    have hTγ : T ^ 2 < u.val.im ^ 2 := by nlinarith
    have hb := abs_arcW_le_far_vendored hT hTγ hw
    have hD : 0 < u.val.im ^ 2 - T ^ 2 := by linarith
    have hnorm : ‖u.val‖ ^ 2 ≤ 2 * u.val.im ^ 2 := by rw [hn]; nlinarith
    have h34 : 3 / 4 * u.val.im ^ 2 ≤ u.val.im ^ 2 - T ^ 2 := by nlinarith
    calc |arcW σ T u.val| * ‖u.val‖ ^ 2 ≤ 2 * T / (u.val.im ^ 2 - T ^ 2) * (2 * u.val.im ^ 2) :=
          mul_le_mul hb hnorm hpos.le (by positivity)
      _ ≤ 6 * T := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hD]; nlinarith
      _ ≤ _ := by nlinarith [Real.pi_pos]




lemma tendsto_div_nhdsGT_half_vendored {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ => c / (σ - 1 / 2)) (𝓝[>] (1 / 2)) atTop := by
  have h : Tendsto (fun σ : ℝ => σ - 1 / 2) (𝓝[>] (1 / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun σ : ℝ => σ - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (1 / 2 : ℝ))).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
        simpa using this
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ; show 0 < σ - 1 / 2; linarith [show 1 / 2 < σ from hσ]
  have := (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hc
  simpa [Function.comp_def, div_eq_mul_inv] using this

lemma tendsto_div_nhdsGT_half_neg_vendored {c : ℝ} (hc : c < 0) :
    Tendsto (fun σ : ℝ => c / (σ - 1 / 2)) (𝓝[>] (1 / 2)) atBot := by
  have := tendsto_neg_atTop_atBot.comp (tendsto_div_nhdsGT_half_vendored (c := -c) (by linarith))
  simpa [Function.comp_def, neg_div] using this

lemma tendsto_arctan_top'_vendored : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
  Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

lemma tendsto_arctan_bot'_vendored : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
  Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds

/-- **Each zero's boundary value**: on the line its mass tends to `π·[|γ| < T]`; off the line, to its value at `½`. -/
lemma tendsto_arcW_vendored {T : ℝ} (hT : 0 < T) (u : ℂ) (hline : u.re = 1 / 2 → |u.im| ≠ T) :
    Tendsto (fun σ => arcW σ T u) (𝓝[>] (1 / 2)) (𝓝 (arcLim T u)) := by
  by_cases hβ : u.re = 1 / 2
  · have hf : (fun σ => arcW σ T u) =
        fun σ => Real.arctan ((T - u.im) / (σ - 1 / 2)) - Real.arctan ((-T - u.im) / (σ - 1 / 2)) := by
      funext σ; simp only [arcW, hβ]
    rw [hf]; simp only [arcLim, hβ, if_true]
    have hne := hline hβ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt]
      have ha : 0 < T - u.im := by linarith [le_abs_self u.im]
      have hb : -T - u.im < 0 := by linarith [neg_abs_le u.im]
      have := (tendsto_arctan_top'_vendored.comp (tendsto_div_nhdsGT_half_vendored ha)).sub
        (tendsto_arctan_bot'_vendored.comp (tendsto_div_nhdsGT_half_neg_vendored hb))
      rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at this; exact this
    · rw [if_neg (by linarith)]
      rcases le_or_gt 0 u.im with h0 | h0
      · rw [abs_of_nonneg h0] at hgt
        have := (tendsto_arctan_bot'_vendored.comp (tendsto_div_nhdsGT_half_neg_vendored (c := T - u.im) (by linarith))).sub
          (tendsto_arctan_bot'_vendored.comp (tendsto_div_nhdsGT_half_neg_vendored (c := -T - u.im) (by linarith)))
        rw [show -(Real.pi / 2) - -(Real.pi / 2) = (0 : ℝ) by ring] at this; exact this
      · rw [abs_of_neg h0] at hgt
        have := (tendsto_arctan_top'_vendored.comp (tendsto_div_nhdsGT_half_vendored (c := T - u.im) (by linarith))).sub
          (tendsto_arctan_top'_vendored.comp (tendsto_div_nhdsGT_half_vendored (c := -T - u.im) (by linarith)))
        rw [show Real.pi / 2 - Real.pi / 2 = (0 : ℝ) by ring] at this; exact this
  · simp only [arcLim, hβ, if_false]
    have hw : (1 / 2 : ℝ) - u.re ≠ 0 := fun h => hβ (by linarith)
    have hc : ContinuousAt (fun σ => arcW σ T u) (1 / 2) := by
      unfold arcW
      exact ((Real.continuous_arctan.continuousAt.comp (continuousAt_const.div
        (continuousAt_id.sub continuousAt_const) hw)).sub
        (Real.continuous_arctan.continuousAt.comp (continuousAt_const.div
        (continuousAt_id.sub continuousAt_const) hw)))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Off the line, a zero and its mirror `1 − ρ̄` carry opposite boundary masses. -/
lemma arcW_half_reflect_vendored (T : ℝ) (u : ℂ) : arcW (1 / 2) T (1 - starRingEnd ℂ u) = -arcW (1 / 2) T u := by
  unfold arcW
  have hre : (1 - starRingEnd ℂ u).re = 1 - u.re := by simp
  have him : (1 - starRingEnd ℂ u).im = u.im := by simp
  rw [hre, him, show (1 / 2 : ℝ) - (1 - u.re) = -((1 / 2 : ℝ) - u.re) by ring, div_neg, div_neg,
    Real.arctan_neg, Real.arctan_neg]
  ring

/-- **The on-line count as a Poisson boundary limit.** The Cauchy (Poisson) masses of the zeros of `ξ` on
`[−T, T]`, summed with multiplicity, tend as `σ → ½⁺` to `π` times the number of zeros on the critical line
with `|γ| < T`: on-line zeros count `π` each, and every off-line pair `ρ, 1 − ρ̄` cancels. -/
theorem tendsto_poisson_count_vendored {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ => ∑' u : XiZeros, (xiDivisor u.val : ℝ) * arcW σ T u.val) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * ∑' u : XiZeros,
        if u.val.re = 1 / 2 ∧ |u.val.im| < T then (xiDivisor u.val : ℝ) else 0)) := by
  set C := 6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)
  set bound : XiZeros → ℝ := fun u => C * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2)
  have hsum : Summable bound := xiZeros_summable_divisor_inv_sq.mul_left C
  have hm : ∀ u : XiZeros, (0 : ℝ) ≤ xiDivisor u.val := fun u => by
    have := xiDivisor_pos_vendored u.2; exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val)
  have hpos : ∀ u : XiZeros, 0 < ‖u.val‖ ^ 2 := fun u => by have := zero_ne_zero' u; positivity
  have hdom : ∀ᶠ σ in 𝓝[>] (1 / 2 : ℝ), ∀ u : XiZeros,
      ‖(xiDivisor u.val : ℝ) * arcW σ T u.val‖ ≤ bound u := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with σ hσ u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm u)]
    have := abs_arcW_le_inv_sq_vendored hT hσ u
    calc (xiDivisor u.val : ℝ) * |arcW σ T u.val|
        ≤ (xiDivisor u.val : ℝ) * (C / ‖u.val‖ ^ 2) := mul_le_mul_of_nonneg_left this (hm u)
      _ = bound u := by simp only [bound]; ring
  have hlim : ∀ u : XiZeros, Tendsto (fun σ => (xiDivisor u.val : ℝ) * arcW σ T u.val) (𝓝[>] (1 / 2))
      (𝓝 ((xiDivisor u.val : ℝ) * arcLim T u.val)) :=
    fun u => (tendsto_arcW_vendored hT u.val (hline u)).const_mul _
  have hmain := tendsto_tsum_of_dominated_convergence hsum hlim hdom
  convert hmain using 2
  -- the limit sum: on-line part π·N₀, off-line part cancels in mirror pairs
  have hgb : ∀ u : XiZeros, ‖(xiDivisor u.val : ℝ) * arcLim T u.val‖ ≤ bound u := fun u =>
    le_of_tendsto (hlim u).norm (hdom.mono fun σ h => h u)
  set A : XiZeros → ℝ := fun u => if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) * arcLim T u.val else 0
  set F : XiZeros → ℝ := fun u => if u.val.re = 1 / 2 then 0 else (xiDivisor u.val : ℝ) * arcLim T u.val
  have hsplit : ∀ u, (xiDivisor u.val : ℝ) * arcLim T u.val = A u + F u := fun u => by
    simp only [A, F]; split_ifs <;> simp
  have hA : Summable A := Summable.of_norm_bounded hsum fun u => by
    simp only [A]; split_ifs
    · exact hgb u
    · simp only [norm_zero]; exact (norm_nonneg _).trans (hgb u)
  have hF : Summable F := Summable.of_norm_bounded hsum fun u => by
    simp only [F]; split_ifs
    · simp only [norm_zero]; exact (norm_nonneg _).trans (hgb u)
    · exact hgb u
  have hF0 : ∑' u, F u = 0 := by
    have hrefl : ∀ u, F (reflZ u) = -F u := fun u => by
      have hre : (reflZ u).val.re = 1 - u.val.re := by
        show (1 - starRingEnd ℂ u.val).re = _; simp
      have hdiv : xiDivisor (reflZ u).val = xiDivisor u.val := xiDivisor_reflect_vendored u.val
      simp only [F]
      by_cases hβ : u.val.re = 1 / 2
      · have : (reflZ u).val.re = 1 / 2 := by rw [hre, hβ]; norm_num
        simp [hβ, this]
      · have : ¬ (reflZ u).val.re = 1 / 2 := by rw [hre]; intro h; exact hβ (by linarith)
        simp only [hβ, this, if_false, hdiv, arcLim]
        have hval : (reflZ u).val = 1 - starRingEnd ℂ u.val := rfl
        rw [hval, arcW_half_reflect_vendored]; ring
    have h1 : ∑' u, F u = ∑' u, F (reflZ u) := (reflZ.tsum_eq F).symm
    simp only [hrefl, tsum_neg] at h1
    linarith
  rw [tsum_congr hsplit, hA.tsum_add hF, hF0, add_zero, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  simp only [A, arcLim]
  by_cases hβ : u.val.re = 1 / 2
  · by_cases hγ : |u.val.im| < T
    · simp [hβ, hγ]; ring
    · simp [hβ, hγ]
  · rw [if_neg (fun h => hβ h.1), if_neg hβ, mul_zero]


/-! ## The Poisson sum is the integral of Re ξ′/ξ on a zero-free vertical segment -/

/-- One Cauchy (Poisson) density integrated over `[−T, T]`. -/
lemma integral_cauchy_term_vendored (w γ T : ℝ) :
    ∫ τ in (-T)..T, w / (w ^ 2 + (τ - γ) ^ 2) = Real.arctan ((T - γ) / w) - Real.arctan ((-T - γ) / w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hd : ∀ τ, w ^ 2 + (τ - γ) ^ 2 ≠ 0 := fun τ => by positivity
  have hderiv : ∀ τ ∈ Set.uIcc (-T) T,
      HasDerivAt (fun τ => Real.arctan ((τ - γ) / w)) (w / (w ^ 2 + (τ - γ) ^ 2)) τ := by
    intro τ _
    have h := (((hasDerivAt_id τ).sub_const γ).div_const w).arctan
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hcont : Continuous fun τ : ℝ => w / (w ^ 2 + (τ - γ) ^ 2) :=
    continuous_const.div (by fun_prop) hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]

lemma integral_abs_cauchy_term_vendored (w γ T : ℝ) (hT : 0 ≤ T) :
    ∫ τ in (-T)..T, |w / (w ^ 2 + (τ - γ) ^ 2)| =
      |Real.arctan ((T - γ) / w) - Real.arctan ((-T - γ) / w)| := by
  have habs : ∀ τ, |w / (w ^ 2 + (τ - γ) ^ 2)| = |w| / (|w| ^ 2 + (τ - γ) ^ 2) := fun τ => by
    rw [abs_div, sq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2 + (τ - γ) ^ 2)]
  simp_rw [habs]
  rw [integral_cauchy_term_vendored]
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw, abs_of_nonneg]
    rw [sub_nonneg, Real.arctan_le_arctan_iff]
    exact div_le_div_of_nonneg_right (by linarith) hw
  · rw [abs_of_neg hw, abs_of_nonpos, div_neg, div_neg, Real.arctan_neg, Real.arctan_neg]
    · ring
    · rw [sub_nonpos, Real.arctan_le_arctan_iff]
      exact div_le_div_of_nonpos_of_le hw.le (by linarith)

/-- **The integrated Poisson formula**: on a vertical segment `Re s = σ ∈ (½, 1)`, `|Im s| ≤ T`, free of zeros,
`∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ` is the sum over the zeros of their Cauchy masses `m_ρ · arcW σ T ρ`. -/
theorem integral_re_logDeriv_xi_vendored {σ T : ℝ} (hT : 0 < T) (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hseg : ∀ τ : ℝ, τ ∈ Set.uIcc (-T) T → xi (σ + τ * I) ≠ 0) :
    ∫ τ in (-T)..T, (logDeriv xi (σ + τ * I)).re =
      ∑' u : XiZeros, (xiDivisor u.val : ℝ) * arcW σ T u.val := by
  set f : XiZeros → ℝ → ℝ := fun u τ =>
    (xiDivisor u.val : ℝ) * ((σ - u.val.re) / ((σ - u.val.re) ^ 2 + (τ - u.val.im) ^ 2))
  have hpt : Set.EqOn (fun τ : ℝ => (logDeriv xi (σ + τ * I)).re) (fun τ => ∑' u, f u τ) (Set.uIcc (-T) T) := by
    intro τ hτ
    simp only [f]
    rw [re_logDeriv_xi_poisson_vendored (hseg τ hτ)]
    refine tsum_congr fun u => ?_
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have hn : ‖(σ : ℂ) + τ * I - u.val‖ ^ 2 = (σ - u.val.re) ^ 2 + (τ - u.val.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hre, hn]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_of_le (by linarith)]
  have hm : ∀ u : XiZeros, (0 : ℝ) ≤ xiDivisor u.val := fun u => by
    have := xiDivisor_pos_vendored u.2; exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val)
  have hmeas : ∀ u, MeasureTheory.AEStronglyMeasurable (f u) (MeasureTheory.volume.restrict (Set.Ioc (-T) T)) := fun u =>
    (by fun_prop : Measurable (f u)).aestronglyMeasurable
  have hint : ∀ u, MeasureTheory.IntegrableOn (f u) (Set.Ioc (-T) T) := fun u => by
    rcases eq_or_ne (σ - u.val.re) 0 with h0 | h0
    · have : f u = fun _ => 0 := funext fun τ => by simp [f, h0]
      rw [this]; exact MeasureTheory.integrableOn_zero
    · have hc : Continuous (f u) := continuous_const.mul
        (continuous_const.div (by fun_prop) fun τ => by positivity)
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hval : ∀ u, ∫ τ in Set.Ioc (-T) T, f u τ = (xiDivisor u.val : ℝ) * arcW σ T u.val := fun u => by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    simp only [f]
    rw [intervalIntegral.integral_const_mul, integral_cauchy_term_vendored]; rfl
  have hnorm : ∀ u, ∫⁻ τ in Set.Ioc (-T) T, ‖f u τ‖ₑ =
      ENNReal.ofReal ((xiDivisor u.val : ℝ) * |arcW σ T u.val|) := fun u => by
    rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hint u)]
    congr 1
    rw [← intervalIntegral.integral_of_le (by linarith)]
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm u)]
    rw [intervalIntegral.integral_const_mul, integral_abs_cauchy_term_vendored _ _ _ hT.le]; rfl
  set C := 6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)
  have hsum : Summable fun u : XiZeros => (xiDivisor u.val : ℝ) * |arcW σ T u.val| := by
    refine Summable.of_nonneg_of_le (fun u => mul_nonneg (hm u) (abs_nonneg _)) (fun u => ?_)
      (xiZeros_summable_divisor_inv_sq.mul_left C)
    have := abs_arcW_le_inv_sq_vendored hT hσ u
    calc (xiDivisor u.val : ℝ) * |arcW σ T u.val| ≤ (xiDivisor u.val : ℝ) * (C / ‖u.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (hm u)
      _ = C * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by ring
  have : Countable XiZeros := xiZeros_countable_vendored
  rw [MeasureTheory.integral_tsum hmeas ?_]
  · exact tsum_congr hval
  · simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hm u) (abs_nonneg _)) hsum]
    exact ENNReal.ofReal_ne_top


/-- Near the critical line the vertical segments are zero-free: only finitely many zeros lie in
`[½, 1] × [−T, T]`, so for `σ` close enough to `½` the segment `Re s = σ`, `|Im s| ≤ T` misses all of them. -/
lemma eventually_segment_zeroFree_vendored (T : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2 : ℝ), ∀ τ : ℝ, τ ∈ Set.uIcc (-T) T → xi ((σ : ℂ) + τ * I) ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := exists_line_nonzero_vendored
  have hfin := RH.ArgumentPrinciple.finite_zeros_rect xi_differentiable ⟨_, ht₀⟩
    ((1 / 2 : ℂ) + ((-T : ℝ) : ℂ) * I) (1 + (T : ℂ) * I)
  set S := hfin.toFinset.filter (fun p => 1 / 2 < p.re)
  have hS : ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2 : ℝ), ∀ p ∈ S, σ < p.re := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have : 1 / 2 < p.re := (Finset.mem_filter.mp hp).2
    filter_upwards [Ioo_mem_nhdsGT this] with σ hσ using hσ.2
  filter_upwards [hS, Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with σ hσS hσ τ hτ hz
  have hmem : (σ : ℂ) + τ * I ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, by simpa using hσ.1⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, hz⟩
    simp only [RH.ArgumentPrinciple.rect, Complex.mem_reProdIm]
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_uIcc]; left; constructor <;> simp <;> linarith [hσ.1, hσ.2]
    · simpa using hτ
  have := hσS _ hmem
  simp at this

/-- **The on-line count from ξ′/ξ, as a Poisson boundary limit.** For `T > 0` with no on-line zero at height
exactly `±T`: `∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ → π · #{on-line zeros, |γ| < T}` as `σ → ½⁺` (with multiplicity). -/
theorem tendsto_integral_re_logDeriv_xi_vendored {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * ∑' u : XiZeros,
        if u.val.re = 1 / 2 ∧ |u.val.im| < T then (xiDivisor u.val : ℝ) else 0)) := by
  refine (tendsto_poisson_count_vendored hT hline).congr' ?_
  filter_upwards [eventually_segment_zeroFree_vendored T, Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)]
    with σ hseg hσ
  exact (integral_re_logDeriv_xi_vendored hT hσ hseg).symm


/-! # Counting the zeros on the line against all the zeros

`N(T)` counts the zeros of `ξ` (with multiplicity) in the box `[−1, 2] × [−T, T]`, `N₀(T)` those on `Re s = ½`.
RH says the zeros are exactly the ones on the line: `RH ⟺ ∀ T, N₀(T) = N(T)`. By the argument principle
(`RH.ArgumentPrinciple`) `N(T)` is the boundary integral of `ξ′/ξ` whenever the boundary avoids the zeros. -/

open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

namespace RH.LineCount


















theorem N₀_le_N_vendored (T : ℝ) : N₀ T ≤ N T :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- At a zero of `ξ` the order is a positive natural number (`ξ` is entire and not identically zero). -/
theorem analyticOrderNatAt_xi_pos_vendored {ρ : ℂ} (h : xi ρ = 0) : 0 < analyticOrderNatAt xi ρ := by
  have han : AnalyticOnNhd ℂ xi Set.univ := fun s _ => xi_differentiable.analyticAt s
  obtain ⟨s₀, hs₀⟩ := xi_ne_zero_somewhere
  have hfin : analyticOrderAt xi ρ ≠ ⊤ := by
    intro htop
    have hloc := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
    exact hs₀ (hloc (Set.mem_univ s₀))
  have hne : analyticOrderAt xi ρ ≠ 0 := by
    rw [Ne, (han ρ (Set.mem_univ _)).analyticOrderAt_eq_zero]; exact not_not.mpr h
  rw [analyticOrderNatAt]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hne ⊢
  simp only [ENat.toNat_natCast]
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne)

theorem mem_boxZeros_vendored {T : ℝ} {ρ : ℂ} : ρ ∈ boxZeros T ↔ ρ ∈ rect (boxLo T) (boxHi T) ∧ xi ρ = 0 := by
  simp [boxZeros]

/-- **The count reduction**: RH holds iff, at every height, the zeros on the line are all the zeros. -/
theorem riemannHypothesis_iff_count_vendored : _root_.RiemannHypothesis ↔ ∀ T : ℝ, N₀ T = N T := by
  constructor
  · intro hRH T
    unfold N₀ N
    congr 1
    refine Finset.filter_true_of_mem fun ρ hρ => ?_
    have hz := (mem_boxZeros_vendored.mp hρ).2
    obtain ⟨hζ, h0, h1⟩ := (xi_zero_iff ρ).mp hz
    refine hRH ρ hζ ?_ ?_
    · rintro ⟨n, rfl⟩
      have : ((-2 * ((n : ℂ) + 1)) : ℂ).re = -2 * ((n : ℝ) + 1) := by simp
      rw [this] at h0; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · rintro rfl; norm_num at h1
  · intro hcount
    refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hζ => ?_
    have hs1 : s.re < 1 := by
      by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
    have hxi : xi s = 0 := (xi_zero_iff s).mpr ⟨hζ, by linarith, hs1⟩
    set T := |s.im|
    have hmem : s ∈ boxZeros T := by
      refine mem_boxZeros_vendored.mpr ⟨?_, hxi⟩
      simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
      refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;>
        linarith [neg_abs_le s.im, le_abs_self s.im]
    have hoff : ¬ s.re = 1 / 2 := by intro h; linarith
    have hlt : N₀ T < N T := by
      unfold N₀ N
      rw [← Finset.sum_filter_add_sum_filter_not (boxZeros T) (fun ρ => ρ.re = 1 / 2)]
      have hpos : 0 < ∑ ρ ∈ (boxZeros T).filter (fun ρ => ¬ ρ.re = 1 / 2), analyticOrderNatAt xi ρ :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨s, Finset.mem_filter.mpr ⟨hmem, hoff⟩, analyticOrderNatAt_xi_pos_vendored hxi⟩
      omega
    exact absurd (hcount T) hlt.ne


/-- **`N(T)` by the argument principle**: when no zero of `ξ` lies on the box's boundary,
`N(T) = (2πi)⁻¹ ∮ ξ′/ξ`. -/
theorem N_eq_rectIntegral_vendored (T : ℝ) (hT : 0 ≤ T) (hbd : ∀ s ∈ bdry (boxLo T) (boxHi T), xi s ≠ 0) :
    (N T : ℂ) = (2 * π * I)⁻¹ * rectIntegral (fun s => 1 * logDeriv xi s) (boxLo T) (boxHi T) := by
  rw [two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable xi_ne_zero_somewhere
    (by simp [boxLo, boxHi]; norm_num) (by simp [boxLo, boxHi]; linarith) hbd (fun _ _ => differentiableAt_const _)]
  simp [N, boxZeros]





theorem hardySeq_zero_pos_vendored : 0 < hardySeq 0 := (Classical.choose_spec (RH.Hardy.hardy_xiLine 0)).1

theorem hardySeq_lt_succ_vendored (n : ℕ) : hardySeq n < hardySeq (n + 1) :=
  (Classical.choose_spec (RH.Hardy.hardy_xiLine (hardySeq n))).1

theorem hardySeq_strictMono_vendored : StrictMono hardySeq := strictMono_nat_of_lt_succ hardySeq_lt_succ_vendored

theorem xi_hardySeq_vendored (n : ℕ) : xi (1 / 2 + (hardySeq n : ℂ) * I) = 0 := by
  cases n with
  | zero => exact (Classical.choose_spec (RH.Hardy.hardy_xiLine 0)).2
  | succ n => exact (Classical.choose_spec (RH.Hardy.hardy_xiLine (hardySeq n))).2

/-- **Hardy, counted**: the zeros on the line, with multiplicity, are unbounded: `N₀(T) → ∞`. -/
theorem N₀_unbounded_vendored (M : ℕ) : M ≤ N₀ (hardySeq M) := by
  set T := hardySeq M
  set S : Finset ℂ := (Finset.range M).image fun k => (1 / 2 : ℂ) + (hardySeq k : ℂ) * I
  have hinj : Set.InjOn (fun k : ℕ => (1 / 2 : ℂ) + (hardySeq k : ℂ) * I) (Finset.range M) := by
    intro a _ b _ hab
    have := congrArg Complex.im hab
    simp at this
    exact hardySeq_strictMono_vendored.injective this
  have hcard : S.card = M := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : S ⊆ (boxZeros T).filter (fun ρ => ρ.re = 1 / 2) := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    have hkM : hardySeq k < T := hardySeq_strictMono_vendored (Finset.mem_range.mp hk)
    have hk0 : 0 < hardySeq k := lt_of_lt_of_le hardySeq_zero_pos_vendored (hardySeq_strictMono_vendored.monotone (Nat.zero_le k))
    refine Finset.mem_filter.mpr ⟨mem_boxZeros_vendored.mpr ⟨?_, xi_hardySeq_vendored k⟩, by simp⟩
    simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  calc M = ∑ ρ ∈ S, 1 := by simp [hcard]
    _ ≤ ∑ ρ ∈ S, analyticOrderNatAt xi ρ := Finset.sum_le_sum fun ρ hρ => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hρ
        exact analyticOrderNatAt_xi_pos_vendored (xi_hardySeq_vendored k)
    _ ≤ N₀ T := Finset.sum_le_sum_of_subset hsub


/-! ## The tie: `N₀(T)` is the Poisson boundary limit of `∫ Re ξ′/ξ` -/

theorem xi_order_ne_top (ρ : ℂ) : analyticOrderAt xi ρ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ xi Set.univ := fun s _ => xi_differentiable.analyticAt s
  obtain ⟨s₀, hs₀⟩ := xi_ne_zero_somewhere
  intro htop
  exact hs₀ (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ s₀))

/-- Mathlib's divisor of `ξ` is its analytic order. -/
theorem xiDivisor_eq_order_vendored (ρ : ℂ) : xiDivisor ρ = (analyticOrderNatAt xi ρ : ℤ) := by
  have han : AnalyticOnNhd ℂ xi Set.univ := fun s _ => xi_differentiable.analyticAt s
  unfold xiDivisor
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han (Set.mem_univ ρ)]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (xi_order_ne_top ρ)
  rw [analyticOrderNatAt, ← hn]
  simp

/-- **`N₀` as a sum over the zeros**: with no on-line zero at height exactly `±T`,
`N₀(T) = Σ_{ρ on the line, |γ| < T} m_ρ`. -/
theorem N₀_eq_tsum_vendored {T : ℝ} (hT : 0 ≤ T) (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    (N₀ T : ℝ) = ∑' u : XiZeros, if u.val.re = 1 / 2 ∧ |u.val.im| < T then (xiDivisor u.val : ℝ) else 0 := by
  set g : ℂ → ℝ := fun z => if z.re = 1 / 2 ∧ |z.im| < T then (xiDivisor z : ℝ) else 0
  have h1 : (∑' u : XiZeros, g u.val) = ∑' z : ℂ, ({z : ℂ | xi z = 0} : Set ℂ).indicator g z :=
    tsum_subtype ({z : ℂ | xi z = 0} : Set ℂ) g
  set B := (boxZeros T).filter (fun ρ => ρ.re = 1 / 2)
  have hsupp : ∀ z ∉ B, ({z : ℂ | xi z = 0} : Set ℂ).indicator g z = 0 := by
    intro z hz
    by_contra hne
    have hxi : xi z = 0 := by
      by_contra h; exact hne (Set.indicator_of_notMem (by simpa using h) g)
    rw [Set.indicator_of_mem (by simpa using hxi)] at hne
    simp only [g] at hne
    split_ifs at hne with hc
    · apply hz
      refine Finset.mem_filter.mpr ⟨mem_boxZeros_vendored.mpr ⟨?_, hxi⟩, hc.1⟩
      simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
      refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;>
        linarith [hc.1, abs_lt.mp hc.2]
    · exact hne rfl
  have h2 := tsum_eq_sum (L := SummationFilter.unconditional ℂ) hsupp
  show (N₀ T : ℝ) = ∑' u : XiZeros, g u.val
  rw [h1, h2]
  unfold N₀
  push_cast
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hρbox, hρre⟩ := Finset.mem_filter.mp hρ
  obtain ⟨hrect, hxi⟩ := mem_boxZeros_vendored.mp hρbox
  have him : |ρ.im| ≤ T := by
    simp [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc] at hrect
    rw [abs_le]
    rcases hrect with ⟨-, h | h⟩ <;> constructor <;> linarith [h.1, h.2, hT]
  have hlt : |ρ.im| < T := lt_of_le_of_ne him (hline ⟨ρ, hxi⟩ hρre)
  rw [Set.indicator_of_mem (by simpa using hxi)]
  simp only [g, hρre, hlt, and_self, if_true, xiDivisor_eq_order_vendored]
  push_cast; rfl

/-- **Tied**: `∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ → π · N₀(T)` as `σ → ½⁺`. -/
theorem tendsto_integral_N₀_vendored {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * N₀ T)) := by
  rw [N₀_eq_tsum_vendored hT.le hline]; exact tendsto_integral_re_logDeriv_xi_vendored hT hline

/-- An off-line zero in the box makes `N₀ < N`. -/
theorem N₀_lt_N_of_offline_vendored {T : ℝ} {s : ℂ} (hxi : xi s = 0) (hoff : s.re ≠ 1 / 2) (hs : |s.im| ≤ T) :
    N₀ T < N T := by
  obtain ⟨-, h0, h1⟩ := (xi_zero_iff s).mp hxi
  have hmem : s ∈ boxZeros T := by
    refine mem_boxZeros_vendored.mpr ⟨?_, hxi⟩
    simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith [abs_le.mp hs]
  unfold N₀ N
  rw [← Finset.sum_filter_add_sum_filter_not (boxZeros T) (fun ρ => ρ.re = 1 / 2)]
  have hpos : 0 < ∑ ρ ∈ (boxZeros T).filter (fun ρ => ¬ ρ.re = 1 / 2), analyticOrderNatAt xi ρ :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨s, Finset.mem_filter.mpr ⟨hmem, hoff⟩, analyticOrderNatAt_xi_pos_vendored hxi⟩
  omega

/-- Heights avoiding the on-line zeros exist above every level. -/
theorem exists_good_height_vendored (a : ℝ) : ∃ T : ℝ, a < T ∧ ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T := by
  set b := max a 0 + 1
  have hfin := (boxZeros b).finite_toSet
  set H : Set ℝ := (fun ρ : ℂ => |ρ.im|) '' (boxZeros b : Set ℂ)
  have hH : H.Finite := hfin.image _
  have hinf : (Set.Ioo (max a 0) b).Infinite := Set.Ioo_infinite (by simp [b])
  obtain ⟨T, hT, hTH⟩ := (hinf.diff hH).nonempty
  refine ⟨T, lt_of_le_of_lt (le_max_left _ _) hT.1, fun u hu heq => hTH ⟨u.val, ?_, heq⟩⟩
  refine mem_boxZeros_vendored.mpr ⟨?_, u.2⟩
  have hb : |u.val.im| ≤ b := by rw [heq]; exact hT.2.le
  simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith [abs_le.mp hb]

/-- **RH as one identity of ξ′/ξ integrals.** RH holds iff for every height `T > 0` avoiding the on-line zeros,
the Poisson boundary limit of `∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ` at `σ → ½⁺` is `π · N(T)`, where `N(T)` counts every
zero in the box (by the argument principle, `N_eq_rectIntegral_vendored`, a contour integral of `ξ′/ξ`). -/
theorem riemannHypothesis_iff_poisson_vendored :
    _root_.RiemannHypothesis ↔ ∀ T : ℝ, 0 < T → (∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) →
      Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
        (𝓝 (Real.pi * N T)) := by
  constructor
  · intro hRH T hT hline
    rw [← (riemannHypothesis_iff_count_vendored.mp hRH T)]
    exact tendsto_integral_N₀_vendored hT hline
  · intro h
    refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hζ => ?_
    have hs1 : s.re < 1 := by
      by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') hζ
    have hxi : xi s = 0 := (xi_zero_iff s).mpr ⟨hζ, by linarith, hs1⟩
    obtain ⟨T, hT, hline⟩ := exists_good_height_vendored (max |s.im| 0)
    have hT0 : 0 < T := lt_of_le_of_lt (le_max_right _ _) hT
    have heq : Real.pi * (N₀ T : ℝ) = Real.pi * N T :=
      tendsto_nhds_unique (tendsto_integral_N₀_vendored hT0 hline) (h T hT0 hline)
    have hNN : (N₀ T : ℝ) = N T := mul_left_cancel₀ Real.pi_pos.ne' heq
    have hlt := N₀_lt_N_of_offline_vendored hxi (fun h => by linarith) (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hT))
    exact absurd (by exact_mod_cast hNN : N₀ T = N T) hlt.ne


end RH.LineCount

-- Intake (not built), 2026-11-05: scratch file work_hammer/NaturalOfMeasure.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.NaturalOfMeasure; `#print axioms` lines dropped.

namespace RH.NaturalOfMeasure

/-! # One positive spectral density, the same at every level, is a natural Hodge realisation

`N = ℝ·H ⊕ {φ : ∫ φ² ρ < ∞}`, `B = a b − (1/π) ∫ φ ψ ρ`, `U g = ĝ`, Fricke `F = id` (windows are even), scaling `ι = id`,
Hecke `T_p (a, φ) = ((p+1) a, 2√p cos(τ log p) φ)`: the photon is the trivial eigenvalue `p + 1`, the primitive part the
tempered multiplier `|2√p cos| ≤ 2√p < p + 1` (Ramanujan's gap). -/

open RH.Thesis RH.NaturalHodge MeasureTheory

section Space
variable (ρ : ℝ → ℝ)

/-- Square-integrable functions against `ρ` on `(0, ∞)`. -/
def L2ρ (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ) (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0))) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)) ∧
    IntegrableOn (fun τ => φ τ ^ 2 * ρ τ) (Set.Ioi 0)}
  add_mem' := by
    rintro φ ψ ⟨hφm, hφ⟩ ⟨hψm, hψ⟩
    refine ⟨hφm.add hψm, ?_⟩
    refine ((hφ.const_mul 2).add (hψ.const_mul 2)).mono' (((hφm.add hψm).pow 2).mul hρm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have h0 := hρ0 τ hτ
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (φ τ - ψ τ), mul_nonneg (sq_nonneg (φ τ - ψ τ)) h0]
  zero_mem' := ⟨aestronglyMeasurable_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφm, hφ⟩
    refine ⟨hφm.const_smul c, ?_⟩
    refine MeasureTheory.IntegrableOn.congr_fun (hφ.const_mul (c ^ 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Square-integrable functions against a measure `μ`. -/
def L2μ (μ : Measure ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | AEStronglyMeasurable φ μ ∧ Integrable (fun τ => φ τ ^ 2) μ}
  add_mem' := by
    rintro φ ψ ⟨hφm, hφ⟩ ⟨hψm, hψ⟩
    refine ⟨hφm.add hψm, ?_⟩
    refine ((hφ.const_mul 2).add (hψ.const_mul 2)).mono' ((hφm.add hψm).pow 2) ?_
    refine Filter.Eventually.of_forall fun τ => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (φ τ - ψ τ)]
  zero_mem' := ⟨aestronglyMeasurable_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφm, hφ⟩
    refine ⟨hφm.const_smul c, ?_⟩
    refine (hφ.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring

end Space

lemma cosTransform_heckeW_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (τ : ℝ) :
    cosTransform (heckeW p g) τ = 2 * Real.sqrt p * Real.cos (τ * Real.log p) * cosTransform g τ := by
  set L := Real.log p
  have hI : ∀ c : ℝ, Integrable (fun w => g w * Real.cos (τ * w + c)) := fun c =>
    (hg.smooth.continuous.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))).integrable_of_hasCompactSupport
      (RH.Thesis.CC.window_hasCompactSupport hg).mul_right
  unfold cosTransform heckeW
  have e1 : ∫ w, g (w + L) * Real.cos (τ * w) = ∫ u, g u * Real.cos (τ * u + (-(τ * L))) := by
    rw [← integral_add_right_eq_self (fun u => g u * Real.cos (τ * u + (-(τ * L)))) L]
    congr 1; ext w; congr 1 <;> ring_nf
  have e2 : ∫ w, g (w - L) * Real.cos (τ * w) = ∫ u, g u * Real.cos (τ * u + τ * L) := by
    rw [← integral_sub_right_eq_self (fun u => g u * Real.cos (τ * u + τ * L)) L]
    congr 1; ext w; congr 1 <;> ring_nf
  have hsplit : (fun w => Real.sqrt p * (g (w + L) + g (w - L)) * Real.cos (τ * w))
      = fun w => Real.sqrt p * (g (w + L) * Real.cos (τ * w) + g (w - L) * Real.cos (τ * w)) := by
    funext w; ring
  have hI1 : Integrable (fun w => g (w + L) * Real.cos (τ * w)) := by
    have := (hI (-(τ * L))).comp_add_right L
    refine this.congr (Filter.Eventually.of_forall fun w => ?_); simp only [Function.comp]; congr 1; ring_nf
  have hI2 : Integrable (fun w => g (w - L) * Real.cos (τ * w)) := by
    have := (hI (τ * L)).comp_sub_right L
    refine this.congr (Filter.Eventually.of_forall fun w => ?_); simp only [Function.comp]; congr 1; ring_nf
  rw [hsplit, integral_const_mul, integral_add hI1 hI2, e1, e2, ← integral_add (hI _) (hI _), ← integral_const_mul]
  rw [← integral_const_mul]
  congr 1; ext u
  rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

/-- The level-`x` windows form a subspace. -/
def windowSub (x : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsWindow x g}
  add_mem' := fun {f g} hf hg =>
    ⟨hf.smooth.add hg.smooth, fun w => by simp [hf.even w, hg.even w],
      fun w hw => by simp [hf.support w hw, hg.support w hw]⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' := fun c f hf =>
    ⟨contDiff_const.smul hf.smooth, fun w => by simp [hf.even w], fun w hw => by simp [hf.support w hw]⟩

lemma integrable_window_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (τ : ℝ) :
    Integrable (fun w => g w * Real.cos (τ * w)) :=
  (hg.smooth.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (RH.Thesis.CC.window_hasCompactSupport hg).mul_right

lemma cosTransform_add_win_vendored {x : ℝ} {f g : ℝ → ℝ} (hf : IsWindow x f) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (f + g) τ = cosTransform f τ + cosTransform g τ := by
  unfold cosTransform
  rw [← integral_add (integrable_window_cos hf τ) (integrable_window_cos hg τ)]
  congr 1; ext w; simp only [Pi.add_apply]; ring

lemma cosTransform_smul_vendored (c : ℝ) (f : ℝ → ℝ) (τ : ℝ) : cosTransform (c • f) τ = c * cosTransform f τ := by
  unfold cosTransform; rw [← integral_const_mul]; congr 1; ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma isWindow_mono_vendored {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 0 < x) (hxy : x ≤ y) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (lt_of_le_of_lt (by
    have := Real.log_le_log hx hxy; linarith) hw)⟩

/-- **The natural compact square from one positive density read by every level.** -/
theorem naturalHodge_of_density_vendored (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    Nonempty NaturalHodgeRealisation := by
  classical
  set V := L2ρ ρ hρ0 hρm
  -- the pairing
  have hpair : ∀ φ ψ : V, IntegrableOn (fun τ => (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ) (Set.Ioi 0) := by
    intro φ ψ
    have h1 := (φ + ψ).2.2; have h2 := φ.2.2; have h3 := ψ.2.2
    refine MeasureTheory.IntegrableOn.congr_fun (((h1.sub h2).sub h3).const_mul (1 / 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]; ring
  let P : V → V → ℝ := fun φ ψ => (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ
  have Padd : ∀ φ₁ φ₂ ψ : V, P (φ₁ + φ₂) ψ = P φ₁ ψ + P φ₂ ψ := by
    intro φ₁ φ₂ ψ; simp only [P]; rw [← mul_add, ← integral_add (hpair φ₁ ψ) (hpair φ₂ ψ)]
    congr 1; congr 1; ext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
  have Psmul : ∀ (c : ℝ) (φ ψ : V), P (c • φ) ψ = c * P φ ψ := by
    intro c φ ψ; simp only [P]
    rw [show (∫ τ in Set.Ioi (0:ℝ), ((c • φ : V) : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ)
        = c * ∫ τ in Set.Ioi (0:ℝ), (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ by
        rw [← integral_const_mul]; congr 1; ext τ; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring]
    ring
  have Psymm : ∀ φ ψ : V, P φ ψ = P ψ φ := by
    intro φ ψ; simp only [P]; congr 1; congr 1; ext τ; ring
  have P0 : ∀ φ : V, P φ 0 = 0 := by intro φ; simp [P]
  -- the form
  let B : LinearMap.BilinForm ℝ (ℝ × V) :=
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm u.2 v.2, Psymm u.2 v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- windows and the Fourier map
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  have hfour : ∀ x (v : W x), cosTransform (v : ℝ → ℝ) ∈ V := by
    intro x v
    by_cases hx : 1 < x
    · exact ⟨(RH.ConnectWeil.cosTransform_continuous (hWmem x hx v)).aestronglyMeasurable,
        hint x hx _ (hWmem x hx v)⟩
    · rw [hWbot x hx v]
      have : cosTransform (0 : ℝ → ℝ) = 0 := by funext τ; simp [cosTransform]
      rw [this]; exact V.zero_mem
  have four_add : ∀ x (v v' : W x), cosTransform ((v + v' : W x) : ℝ → ℝ) = cosTransform v + cosTransform v' := by
    intro x v v'
    by_cases hx : 1 < x
    · funext τ; simp only [Submodule.coe_add, Pi.add_apply]; exact cosTransform_add_win_vendored (hWmem x hx v) (hWmem x hx v') τ
    · have e : ∀ u : W x, cosTransform (u : ℝ → ℝ) = 0 := fun u => by
        rw [hWbot x hx u]; funext τ; simp [cosTransform]
      rw [e, e, e, add_zero]
  let Fo : ∀ x, W x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ⟨cosTransform v, hfour x v⟩
      map_add' := fun v v' => by ext1; simp only [Submodule.coe_add]; exact four_add x v v'
      map_smul' := fun c v => by
        ext1; funext τ
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact cosTransform_smul_vendored c v τ }
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x =>
    Submodule.projectionOnto (W x) (hcompl x).choose (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  let U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] ℝ × V := fun x => LinearMap.inr ℝ ℝ V ∘ₗ Fo x ∘ₗ proj x
  have hU : ∀ x, 1 < x → ∀ g, IsWindow x g → ((U x g).2 : ℝ → ℝ) = cosTransform g ∧ (U x g).1 = 0 := by
    intro x hx g hg
    refine ⟨?_, rfl⟩
    show cosTransform ((proj x g : W x) : ℝ → ℝ) = cosTransform g
    rw [hproj x hx g hg]
  -- Hecke multiplier
  have hmul : ∀ p : ℕ, ∀ φ : V, (fun τ => 2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ∈ V := by
    intro p φ
    obtain ⟨hφm, hφ⟩ := φ.2
    refine ⟨((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
      hφm, ?_⟩
    refine (hφ.const_mul (4 * p)).mono' ?_ ?_
    · exact ((((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
        hφm).pow 2).mul hρm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h0 := hρ0 τ hτ
      have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
      have hc := Real.cos_sq_le_one (τ * Real.log p)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2 * ρ τ
          = 4 * p * (Real.cos (τ * Real.log p) ^ 2) * ((φ : ℝ → ℝ) τ ^ 2 * ρ τ) := by
        rw [show (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
            = 4 * (Real.sqrt p ^ 2) * Real.cos (τ * Real.log p) ^ 2 * (φ : ℝ → ℝ) τ ^ 2 by ring, hs]; ring
      rw [this]
      have hb : 0 ≤ (φ : ℝ → ℝ) τ ^ 2 * ρ τ := by positivity
      have hp : (0:ℝ) ≤ 4 * p := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hp hb)]
  let Mp : ℕ → V →ₗ[ℝ] V := fun p =>
    { toFun := fun φ => ⟨_, hmul p φ⟩
      map_add' := fun φ ψ => by ext1; funext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        ext1; funext τ
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T : ℕ → (ℝ × V) →ₗ[ℝ] ℝ × V := fun p => ((p : ℝ) + 1) • LinearMap.inl ℝ ℝ V ∘ₗ LinearMap.fst ℝ ℝ V
    + LinearMap.inr ℝ ℝ V ∘ₗ Mp p ∘ₗ LinearMap.snd ℝ ℝ V
  have hT : ∀ p (u : ℝ × V), (T p u).1 = ((p : ℝ) + 1) * u.1 ∧ T p u = (((p : ℝ) + 1) * u.1, Mp p u.2) := by
    intro p u; simp [T]
  have hUv : ∀ x, 1 < x → ∀ g, IsWindow x g → ∀ τ, ((U x g).2 : ℝ → ℝ) τ = cosTransform g τ :=
    fun x hx g hg τ => congrFun (hU x hx g hg).1 τ
  let NN : ℝ → Type := fun _ => ℝ × V
  let BB : ∀ x, LinearMap.BilinForm ℝ (NN x) := fun _ => B
  let HH : ∀ x, NN x := fun _ => ((1 : ℝ), (0 : V))
  let UU : ∀ x, (ℝ → ℝ) →ₗ[ℝ] NN x := fun x => U x
  let FF : ∀ x, NN x →ₗ[ℝ] NN x := fun x => LinearMap.id
  let TT : ∀ x, ℕ → NN x →ₗ[ℝ] NN x := fun x p => T p
  let II : ∀ x y, NN x →ₗ[ℝ] NN y := fun x y => LinearMap.id
  refine ⟨{ N := NN, B := BB, H := HH,
            U := UU,
            symm := ?_, pos := ?_, orth := ?_, weil_eq := ?_, hodge := ?_,
            nat := {
      F := FF,
      F_invol := ?_,
      F_isom := ?_,
      F_H := ?_,
      F_U := ?_,
      T := TT,
      T_selfAdj := ?_,
      T_F := ?_,
      T_H := ?_,
      T_U := ?_,
      ι := II,
      ι_id := ?_,
      ι_comp := ?_,
      ι_B := ?_,
      ι_H := ?_,
      ι_U := ?_,
      ι_F := ?_,
      ι_T := ?_ } }⟩
  · intro x _ a b; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx g hg _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2, P0]; ring
  · intro x hx g hg hM
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2]
    simp only [P, hUv x hx g hg]
    rw [hW x hx g hg hM]; ring_nf
  · intro x _ D hD
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply] at hD ⊢
    rw [P0] at hD
    have h1 : D.1 = 0 := by simpa using hD
    rw [h1, zero_mul, zero_sub, neg_nonpos]
    simp only [P]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_)
    have := hρ0 τ hτ
    nlinarith [sq_nonneg ((D.2 : ℝ → ℝ) τ)]
  · intro x v; rfl
  · intro x _ a b; rfl
  · intro x _; rfl
  · intro x hx g hg _
    show U x (frickeW g) = U x g
    congr 1; funext w; exact hg.even w
  · intro x _ p _ a b
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply, (hT p a).2, (hT p b).2]
    have : P (Mp p a.2) b.2 = P a.2 (Mp p b.2) := by
      simp only [P]; congr 1; congr 1; ext τ; simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [this]; ring
  · intro x p _ a; rfl
  · intro x _ p _
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    show (((p : ℝ) + 1) * (1 : ℝ), Mp p (0 : V)) = ((p : ℝ) + 1) • ((1 : ℝ), (0 : V))
    rw [Prod.smul_mk, smul_eq_mul, smul_zero, map_zero]
  · intro x hx p _ g hg _ hhg
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    ext τ
    · simp [(hU x hx _ hhg).2, (hU x hx g hg).2]
    · simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hUv x hx _ hhg, hUv x hx g hg, cosTransform_heckeW_vendored hg]
  · intro x v; rfl
  · intro x y z _ _ _ v; rfl
  · intro x y _ _ a b; rfl
  · intro x y _ _; rfl
  · intro x y hx hxy g hg _
    show U x g = U y g
    have hy : 1 < y := lt_of_lt_of_le hx hxy
    have hgy : IsWindow y g := isWindow_mono_vendored hg (by linarith) hxy
    ext τ
    · rw [(hU x hx g hg).2, (hU y hy g hgy).2]
    · rw [hUv x hx g hg, hUv y hy g hgy]
  · intro x y _ _ v; rfl
  · intro x y _ _ p _ v; rfl

/-- **RH from one positive density read by every level, through the natural compact square.** -/
theorem riemannHypothesis_of_density_vendored (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (naturalHodge_of_density_vendored ρ hρ0 hρm hint hW).some

/-- **The natural compact square from one positive measure read by every level** (the zeros' spectral measure under RH). -/
theorem naturalHodge_of_measure_vendored (μ : Measure ℝ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → Integrable (fun τ => cosTransform g τ ^ 2) μ)
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ, cosTransform g τ ^ 2 ∂μ) :
    Nonempty NaturalHodgeRealisation := by
  classical
  set V := L2μ μ
  -- the pairing
  have hpair : ∀ φ ψ : V, Integrable (fun τ => (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ) μ := by
    intro φ ψ
    have h1 := (φ + ψ).2.2; have h2 := φ.2.2; have h3 := ψ.2.2
    refine (((h1.sub h2).sub h3).const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]; ring
  let P : V → V → ℝ := fun φ ψ => (1 / Real.pi) * ∫ τ, (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ
  have Padd : ∀ φ₁ φ₂ ψ : V, P (φ₁ + φ₂) ψ = P φ₁ ψ + P φ₂ ψ := by
    intro φ₁ φ₂ ψ; simp only [P]; rw [← mul_add, ← integral_add (hpair φ₁ ψ) (hpair φ₂ ψ)]
    congr 1; congr 1; ext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
  have Psmul : ∀ (c : ℝ) (φ ψ : V), P (c • φ) ψ = c * P φ ψ := by
    intro c φ ψ; simp only [P]
    rw [show (∫ τ, ((c • φ : V) : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ)
        = c * ∫ τ, (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ by
        rw [← integral_const_mul]; congr 1; ext τ; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring]
    ring
  have Psymm : ∀ φ ψ : V, P φ ψ = P ψ φ := by
    intro φ ψ; simp only [P]; congr 1; congr 1; ext τ; ring
  have P0 : ∀ φ : V, P φ 0 = 0 := by intro φ; simp [P]
  -- the form
  let B : LinearMap.BilinForm ℝ (ℝ × V) :=
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm u.2 v.2, Psymm u.2 v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- windows and the Fourier map
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  have hfour : ∀ x (v : W x), cosTransform (v : ℝ → ℝ) ∈ V := by
    intro x v
    by_cases hx : 1 < x
    · exact ⟨(RH.ConnectWeil.cosTransform_continuous (hWmem x hx v)).aestronglyMeasurable,
        hint x hx _ (hWmem x hx v)⟩
    · rw [hWbot x hx v]
      have : cosTransform (0 : ℝ → ℝ) = 0 := by funext τ; simp [cosTransform]
      rw [this]; exact V.zero_mem
  have four_add : ∀ x (v v' : W x), cosTransform ((v + v' : W x) : ℝ → ℝ) = cosTransform v + cosTransform v' := by
    intro x v v'
    by_cases hx : 1 < x
    · funext τ; simp only [Submodule.coe_add, Pi.add_apply]; exact cosTransform_add_win_vendored (hWmem x hx v) (hWmem x hx v') τ
    · have e : ∀ u : W x, cosTransform (u : ℝ → ℝ) = 0 := fun u => by
        rw [hWbot x hx u]; funext τ; simp [cosTransform]
      rw [e, e, e, add_zero]
  let Fo : ∀ x, W x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ⟨cosTransform v, hfour x v⟩
      map_add' := fun v v' => by ext1; simp only [Submodule.coe_add]; exact four_add x v v'
      map_smul' := fun c v => by
        ext1; funext τ
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact cosTransform_smul_vendored c v τ }
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x =>
    Submodule.projectionOnto (W x) (hcompl x).choose (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  let U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] ℝ × V := fun x => LinearMap.inr ℝ ℝ V ∘ₗ Fo x ∘ₗ proj x
  have hU : ∀ x, 1 < x → ∀ g, IsWindow x g → ((U x g).2 : ℝ → ℝ) = cosTransform g ∧ (U x g).1 = 0 := by
    intro x hx g hg
    refine ⟨?_, rfl⟩
    show cosTransform ((proj x g : W x) : ℝ → ℝ) = cosTransform g
    rw [hproj x hx g hg]
  -- Hecke multiplier
  have hmul : ∀ p : ℕ, ∀ φ : V, (fun τ => 2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ∈ V := by
    intro p φ
    obtain ⟨hφm, hφ⟩ := φ.2
    have hcm : AEStronglyMeasurable (fun τ : ℝ => 2 * Real.sqrt p * Real.cos (τ * Real.log p)) μ :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    refine ⟨hcm.mul hφm, (hφ.const_mul (4 * p)).mono' ((hcm.mul hφm).pow 2) (Filter.Eventually.of_forall fun τ => ?_)⟩
    have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
    have hc := Real.cos_sq_le_one (τ * Real.log p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
        = 4 * p * (Real.cos (τ * Real.log p) ^ 2) * ((φ : ℝ → ℝ) τ ^ 2) := by
      rw [show (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
          = 4 * (Real.sqrt p ^ 2) * Real.cos (τ * Real.log p) ^ 2 * (φ : ℝ → ℝ) τ ^ 2 by ring, hs]
    rw [this]
    have hb : 0 ≤ (φ : ℝ → ℝ) τ ^ 2 := by positivity
    have hp : (0:ℝ) ≤ 4 * p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hp hb)]
  let Mp : ℕ → V →ₗ[ℝ] V := fun p =>
    { toFun := fun φ => ⟨_, hmul p φ⟩
      map_add' := fun φ ψ => by ext1; funext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        ext1; funext τ
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T : ℕ → (ℝ × V) →ₗ[ℝ] ℝ × V := fun p => ((p : ℝ) + 1) • LinearMap.inl ℝ ℝ V ∘ₗ LinearMap.fst ℝ ℝ V
    + LinearMap.inr ℝ ℝ V ∘ₗ Mp p ∘ₗ LinearMap.snd ℝ ℝ V
  have hT : ∀ p (u : ℝ × V), (T p u).1 = ((p : ℝ) + 1) * u.1 ∧ T p u = (((p : ℝ) + 1) * u.1, Mp p u.2) := by
    intro p u; simp [T]
  have hUv : ∀ x, 1 < x → ∀ g, IsWindow x g → ∀ τ, ((U x g).2 : ℝ → ℝ) τ = cosTransform g τ :=
    fun x hx g hg τ => congrFun (hU x hx g hg).1 τ
  let NN : ℝ → Type := fun _ => ℝ × V
  let BB : ∀ x, LinearMap.BilinForm ℝ (NN x) := fun _ => B
  let HH : ∀ x, NN x := fun _ => ((1 : ℝ), (0 : V))
  let UU : ∀ x, (ℝ → ℝ) →ₗ[ℝ] NN x := fun x => U x
  let FF : ∀ x, NN x →ₗ[ℝ] NN x := fun x => LinearMap.id
  let TT : ∀ x, ℕ → NN x →ₗ[ℝ] NN x := fun x p => T p
  let II : ∀ x y, NN x →ₗ[ℝ] NN y := fun x y => LinearMap.id
  refine ⟨{ N := NN, B := BB, H := HH,
            U := UU,
            symm := ?_, pos := ?_, orth := ?_, weil_eq := ?_, hodge := ?_,
            nat := {
      F := FF,
      F_invol := ?_,
      F_isom := ?_,
      F_H := ?_,
      F_U := ?_,
      T := TT,
      T_selfAdj := ?_,
      T_F := ?_,
      T_H := ?_,
      T_U := ?_,
      ι := II,
      ι_id := ?_,
      ι_comp := ?_,
      ι_B := ?_,
      ι_H := ?_,
      ι_U := ?_,
      ι_F := ?_,
      ι_T := ?_ } }⟩
  · intro x _ a b; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx g hg _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2, P0]; ring
  · intro x hx g hg hM
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2]
    simp only [P, hUv x hx g hg]
    rw [hW x hx g hg hM]; ring_nf
  · intro x _ D hD
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply] at hD ⊢
    rw [P0] at hD
    have h1 : D.1 = 0 := by simpa using hD
    rw [h1, zero_mul, zero_sub, neg_nonpos]
    simp only [P]
    exact mul_nonneg (by positivity) (integral_nonneg fun τ => mul_self_nonneg _)
  · intro x v; rfl
  · intro x _ a b; rfl
  · intro x _; rfl
  · intro x hx g hg _
    show U x (frickeW g) = U x g
    congr 1; funext w; exact hg.even w
  · intro x _ p _ a b
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply, (hT p a).2, (hT p b).2]
    have : P (Mp p a.2) b.2 = P a.2 (Mp p b.2) := by
      simp only [P]; congr 1; congr 1; ext τ; simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [this]; ring
  · intro x p _ a; rfl
  · intro x _ p _
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    show (((p : ℝ) + 1) * (1 : ℝ), Mp p (0 : V)) = ((p : ℝ) + 1) • ((1 : ℝ), (0 : V))
    rw [Prod.smul_mk, smul_eq_mul, smul_zero, map_zero]
  · intro x hx p _ g hg _ hhg
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    ext τ
    · simp [(hU x hx _ hhg).2, (hU x hx g hg).2]
    · simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hUv x hx _ hhg, hUv x hx g hg, cosTransform_heckeW_vendored hg]
  · intro x v; rfl
  · intro x y z _ _ _ v; rfl
  · intro x y _ _ a b; rfl
  · intro x y _ _; rfl
  · intro x y hx hxy g hg _
    show U x g = U y g
    have hy : 1 < y := lt_of_lt_of_le hx hxy
    have hgy : IsWindow y g := isWindow_mono_vendored hg (by linarith) hxy
    ext τ
    · rw [(hU x hx g hg).2, (hU y hy g hgy).2]
    · rw [hUv x hx g hg, hUv y hy g hgy]
  · intro x y _ _ v; rfl
  · intro x y _ _ p _ v; rfl

theorem riemannHypothesis_of_measure_vendored (μ : Measure ℝ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → Integrable (fun τ => cosTransform g τ ^ 2) μ)
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ, cosTransform g τ ^ 2 ∂μ) :
    _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (naturalHodge_of_measure_vendored μ hint hW).some

end RH.NaturalOfMeasure


/-! ## The wiring: the boundary measure of ξ′/ξ into the natural Hodge realisation -/

namespace RH.Wire

open RH.Thesis MeasureTheory







lemma wt_nonneg_vendored (u : XiZeros) : 0 ≤ wt u := by
  unfold wt; split_ifs
  · have := xiDivisor_pos_vendored u.2
    exact mul_nonneg Real.pi_pos.le (by exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val))
  · exact le_rfl

lemma coeff_eq_vendored (u : XiZeros) :
    (if u.val.re = 1 / 2 then ENNReal.ofReal (Real.pi * xiDivisor u.val) else 0) = ENNReal.ofReal (wt u) := by
  unfold wt; split_ifs <;> simp

/-- **ĝ² is integrable against μ₀**, for every window, unconditionally. -/
theorem integrable_boundaryMeasure_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) boundaryMeasure := by
  obtain ⟨C, hC, hdec⟩ := RH.ConnectWeil.cosTransform_decay hg
  have hcont : Continuous fun τ => cosTransform g τ ^ 2 := (RH.ConnectWeil.cosTransform_continuous hg).pow 2
  set K := 4 * Real.pi ^ 2 * C ^ 2
  have hpt : ∀ u : XiZeros, wt u * cosTransform g u.val.im ^ 2 ≤
      K * Real.pi * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by
    intro u
    unfold wt
    split_ifs with hβ
    · have hm : (0 : ℝ) ≤ xiDivisor u.val := by
        have := xiDivisor_pos_vendored u.2; exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val)
      set γ := u.val.im
      have hn : ‖u.val‖ ^ 2 = 1 / 4 + γ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ]; ring
      have hp := Real.pi_pos
      have hD : 0 < 1 + γ ^ 2 / (4 * Real.pi ^ 2) := by positivity
      have h1 : |cosTransform g γ| ≤ C / (1 + γ ^ 2 / (4 * Real.pi ^ 2)) := by
        rw [le_div_iff₀ hD]; exact hdec γ
      have h2 : cosTransform g γ ^ 2 ≤ K / (1 / 4 + γ ^ 2) := by
        have hsq : cosTransform g γ ^ 2 ≤ (C / (1 + γ ^ 2 / (4 * Real.pi ^ 2))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        refine hsq.trans ?_
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hD1 : 1 ≤ 1 + γ ^ 2 / (4 * Real.pi ^ 2) := by
          have : 0 ≤ γ ^ 2 / (4 * Real.pi ^ 2) := by positivity
          linarith
        have hkey : 1 / 4 + γ ^ 2 ≤ 4 * Real.pi ^ 2 * (1 + γ ^ 2 / (4 * Real.pi ^ 2)) := by
          rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith
        have hsq' : (1 + γ ^ 2 / (4 * Real.pi ^ 2)) ≤ (1 + γ ^ 2 / (4 * Real.pi ^ 2)) ^ 2 := by nlinarith
        simp only [K]
        nlinarith [sq_nonneg C, mul_le_mul_of_nonneg_left hsq' (by positivity : (0:ℝ) ≤ 4 * Real.pi ^ 2 * C ^ 2)]
      rw [hn]
      calc Real.pi * (xiDivisor u.val : ℝ) * cosTransform g γ ^ 2
          ≤ Real.pi * (xiDivisor u.val : ℝ) * (K / (1 / 4 + γ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K * Real.pi * ((xiDivisor u.val : ℝ) / (1 / 4 + γ ^ 2)) := by ring
    · simp only [zero_mul]
      have : (0 : ℝ) ≤ xiDivisor u.val := by
        have := xiDivisor_pos_vendored u.2; exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val)
      have : 0 < ‖u.val‖ ^ 2 := by have := zero_ne_zero' u; positivity
      positivity
  have hsum : Summable fun u : XiZeros => wt u * cosTransform g u.val.im ^ 2 :=
    Summable.of_nonneg_of_le (fun u => mul_nonneg (wt_nonneg_vendored u) (sq_nonneg _)) hpt
      (xiZeros_summable_divisor_inv_sq.mul_left (K * Real.pi))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral boundaryMeasure
  rw [lintegral_sum_measure]
  have : ∀ u : XiZeros, ∫⁻ τ, ‖cosTransform g τ ^ 2‖ₑ ∂((if u.val.re = 1 / 2 then
      ENNReal.ofReal (Real.pi * xiDivisor u.val) else 0) • Measure.dirac u.val.im) =
      ENNReal.ofReal (wt u * cosTransform g u.val.im ^ 2) := fun u => by
    rw [lintegral_smul_measure, lintegral_dirac' _ (hcont.measurable.enorm), coeff_eq_vendored, smul_eq_mul,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (wt_nonneg_vendored u)]
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (wt_nonneg_vendored u) (sq_nonneg _)) hsum]
  exact ENNReal.ofReal_lt_top

/-- `∫ ĝ² dμ₀ = π Σ_{ρ on the line} m_ρ ĝ(γ)²`. -/
theorem integral_boundaryMeasure_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ, cosTransform g τ ^ 2 ∂boundaryMeasure = ∑' u : XiZeros, wt u * cosTransform g u.val.im ^ 2 := by
  have hcont : Continuous fun τ => cosTransform g τ ^ 2 := (RH.ConnectWeil.cosTransform_continuous hg).pow 2
  unfold boundaryMeasure
  rw [integral_sum_measure (integrable_boundaryMeasure_vendored hg)]
  refine tsum_congr fun u => ?_
  rw [integral_smul_measure, integral_dirac, coeff_eq_vendored, ENNReal.toReal_ofReal (wt_nonneg_vendored u), smul_eq_mul]

/-- **The wiring.** If the Weil form of every photon-free window equals the sum over the zeros **on the line**,
`W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)²` (i.e. `(1/π)∫ĝ² dμ₀` with `μ₀` the Poisson boundary measure of `ξ′/ξ`),
then RH holds: `μ₀` is fed to `naturalHodge_of_measure_vendored`, and the sealed `rh_of_natural` closes. -/
theorem riemannHypothesis_of_weil_eq_onLine_vendored
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        cosTransform g u.val.im ^ 2) :
    _root_.RiemannHypothesis := by
  refine RH.NaturalOfMeasure.riemannHypothesis_of_measure_vendored boundaryMeasure
    (fun x _ g hg => integrable_boundaryMeasure_vendored hg) (fun x hx g hg hM => ?_)
  rw [integral_boundaryMeasure_vendored hg, hW x hx g hg hM, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  unfold wt; split_ifs
  · field_simp
  · simp


end RH.Wire
