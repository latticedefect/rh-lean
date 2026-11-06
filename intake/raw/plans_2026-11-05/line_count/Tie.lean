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

-- Intake (not built), 2026-11-05 (Tom: "Yes, tie them"): the line count tied to the Poisson boundary limit, in one
-- file: a verbatim copy of the hammer scratch XiReflect (Lagarias's Poisson formula for Re ξ′/ξ), then PoissonCount
-- (the Cauchy-mass limit), then LineCount (N, N₀, the count reduction, Hardy counted), then the tie. Headline:
-- `RH.LineCount.riemannHypothesis_iff_poisson`. All pure trio, no sorry.


/-! # The zeros of ξ are symmetric with multiplicity under `ρ ↦ 1 − ρ̄` -/

open RH.Thesis RH.Thesis.Xi Complex Filter Topology

lemma xi_one_sub' (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma xi_reflect (w : ℂ) : xi w = starRingEnd ℂ (xi (1 - starRingEnd ℂ w)) := by
  rw [xi_one_sub', xi_conj, Complex.conj_conj]

/-- The reflected cofactor is analytic. -/
lemma analyticAt_reflect {g : ℂ → ℂ} {u : ℂ} (hg : AnalyticAt ℂ g u) :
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


lemma xi_analyticAt (z : ℂ) : AnalyticAt ℂ xi z := xi_differentiable.analyticAt z

lemma xi_not_eventually_zero (u : ℂ) : ¬ ∀ᶠ z in 𝓝 u, xi z = 0 := by
  intro hev
  have hzero := (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ u) hev
  have := hzero (Set.mem_univ 0)
  simp [xi] at this

lemma xi_meromorphicOn : MeromorphicOn xi Set.univ :=
  fun z _ => (xi_analyticAt z).meromorphicAt

/-- **Multiplicities are symmetric**: `xiDivisor (1 − ρ̄) = xiDivisor ρ`. -/
theorem xiDivisor_reflect (u : ℂ) : xiDivisor (1 - starRingEnd ℂ u) = xiDivisor u := by
  obtain ⟨n, g, hg, hgu, heq⟩ :=
    (xi_analyticAt u).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (xi_not_eventually_zero u)
  set v := 1 - starRingEnd ℂ u
  set h : ℂ → ℂ := fun w => (-1) ^ n * starRingEnd ℂ (g (1 - starRingEnd ℂ w))
  have hh : AnalyticAt ℂ h v := analyticAt_const.mul (analyticAt_reflect hg)
  have hhv : h v ≠ 0 := by
    simp only [h, v, map_sub, map_one, Complex.conj_conj, sub_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((map_ne_zero _).mpr hgu)
  have ht : Tendsto (fun w : ℂ => 1 - starRingEnd ℂ w) (𝓝 v) (𝓝 u) := by
    have : Continuous (fun w : ℂ => 1 - starRingEnd ℂ w) := continuous_const.sub Complex.continuous_conj
    simpa [v] using this.tendsto v
  have heqv : ∀ᶠ w in 𝓝 v, xi w = (w - v) ^ n • h w := by
    filter_upwards [ht.eventually heq] with w hw
    rw [xi_reflect w, hw]
    simp only [smul_eq_mul, map_mul, map_pow, h]
    have e : starRingEnd ℂ (1 - starRingEnd ℂ w - u) = -(w - v) := by
      simp only [v, map_sub, map_one, Complex.conj_conj]; ring
    rw [e, neg_pow]; ring
  have hord : ∀ x (k : ℂ → ℂ), AnalyticAt ℂ k x → k x ≠ 0 → (∀ᶠ z in 𝓝 x, xi z = (z - x) ^ n • k z) →
      meromorphicOrderAt xi x = (n : ℤ) := by
    intro x k hk hkx hev
    rw [meromorphicOrderAt_eq_int_iff (xi_analyticAt x).meromorphicAt]
    exact ⟨k, hk, hkx, (eventually_nhdsWithin_of_eventually_nhds hev).mono fun z hz => by rw [hz, zpow_natCast]⟩
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply xi_meromorphicOn (Set.mem_univ _),
    MeromorphicOn.divisor_apply xi_meromorphicOn (Set.mem_univ _), hord v h hh hhv heqv, hord u g hg hgu heq]


lemma xiDivisor_pos {u : ℂ} (hu : xi u = 0) : 1 ≤ xiDivisor u := by
  obtain ⟨n, g, hg, hgu, heq⟩ :=
    (xi_analyticAt u).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (xi_not_eventually_zero u)
  have hn : n ≠ 0 := by
    rintro rfl; have := heq.self_of_nhds; simp at this; exact hgu (this ▸ hu)
  have hord : meromorphicOrderAt xi u = (n : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (xi_analyticAt u).meromorphicAt]
    exact ⟨g, hg, hgu, (eventually_nhdsWithin_of_eventually_nhds heq).mono fun z hz => by rw [hz, zpow_natCast]⟩
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply xi_meromorphicOn (Set.mem_univ _), hord]
  simp only [WithTop.untop₀_coe]; omega

lemma xiZeros_summable_inv_sq' : Summable (fun u : XiZeros => 1 / ‖u.val‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun u => by positivity) (fun u => ?_) RH.Thesis.Xi.xiZeros_summable_divisor_inv_sq
  have h1 : (1 : ℝ) ≤ xiDivisor u.val := by exact_mod_cast xiDivisor_pos u.2
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- For every `c`, `Σ 1/‖c − ρ‖²` and `Σ m_ρ/‖c − ρ‖²` converge (away from zeros at `c`, finitely many terms are big). -/
lemma xiZeros_summable_shift (c : ℂ) :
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
  have hm : (0:ℝ) ≤ xiDivisor u.val := by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos u.2))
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


lemma deriv_xi_one_sub (s : ℂ) : deriv xi (1 - s) = -deriv xi s := by
  have h : (fun z => xi (1 - z)) = xi := funext xi_one_sub'
  have hd : HasDerivAt (fun z => xi (1 - z)) (deriv xi (1 - s) * (-1)) s := by
    have := (xi_differentiable (1 - s)).hasDerivAt
    exact this.comp s ((hasDerivAt_id s).const_sub 1)
  rw [h] at hd
  have := hd.deriv
  linear_combination this

lemma deriv_xi_conj (s : ℂ) : deriv xi (starRingEnd ℂ s) = starRingEnd ℂ (deriv xi s) := by
  have h := ((xi_differentiable s).hasDerivAt).conj_conj
  have hfun : (starRingEnd ℂ ∘ xi ∘ starRingEnd ℂ) = xi := by
    funext z; simp only [Function.comp_apply, xi_conj, Complex.conj_conj]
  rw [hfun] at h
  exact h.deriv

/-- **On the critical line, `Re (ξ'/ξ) = 0`**, wherever `ξ ≠ 0`. -/
theorem re_logDeriv_xi_on_line (t : ℝ) :
    (logDeriv xi (1 / 2 + t * I)).re = 0 := by
  set s : ℂ := 1 / 2 + t * I
  have hcs : starRingEnd ℂ s = 1 - s := by
    apply Complex.ext <;> simp [s]; norm_num
  have h1 : logDeriv xi (1 - s) = -logDeriv xi s := by
    simp only [logDeriv_apply, deriv_xi_one_sub, xi_one_sub', neg_div]
  have h2 : logDeriv xi (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xi s) := by
    simp only [logDeriv_apply, deriv_xi_conj, xi_conj, map_div₀]
  rw [hcs, h1] at h2
  have := congrArg Complex.re h2
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith


/-- The zeros are countable. -/
lemma xiZeros_countable : Countable XiZeros := by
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
lemma exists_line_nonzero : ∃ t : ℝ, xi (1 / 2 + t * I) ≠ 0 := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective (fun t : ℝ => (⟨1 / 2 + t * I, h t⟩ : XiZeros)) := by
    intro a b hab
    have := congrArg (fun u : XiZeros => (u.val).im) hab
    simpa using this
  have : Countable ℝ := @Function.Injective.countable _ _ xiZeros_countable _ hinj
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)


/-- The reflection `ρ ↦ 1 − ρ̄` of the zero set. -/
noncomputable def reflZ : XiZeros ≃ XiZeros where
  toFun u := ⟨1 - starRingEnd ℂ u.val, by
    have := xi_reflect (1 - starRingEnd ℂ u.val)
    simp only [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at this
    rw [this, u.2, map_zero]⟩
  invFun u := ⟨1 - starRingEnd ℂ u.val, by
    have := xi_reflect (1 - starRingEnd ℂ u.val)
    simp only [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at this
    rw [this, u.2, map_zero]⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

lemma zero_re_bounds (u : XiZeros) : 0 < u.val.re ∧ u.val.re < 1 := by
  obtain ⟨-, h0, h1⟩ := (xi_zero_iff u.val).mp u.2; exact ⟨h0, h1⟩

lemma ne_of_xi_ne {c : ℂ} (hc : xi c ≠ 0) (u : XiZeros) : c - u.val ≠ 0 := by
  intro h; apply hc; rw [sub_eq_zero.mp h]; exact u.2

lemma zero_ne_zero' (u : XiZeros) : u.val ≠ 0 := by
  intro h0; have := u.2; rw [h0] at this; simp [xi] at this

lemma summable_hadamard {c : ℂ} (hc : xi c ≠ 0) :
    Summable (fun u : XiZeros => (xiDivisor u.val : ℂ) * (1 / (c - u.val) + 1 / u.val)) := by
  have h1 := RH.Thesis.Xi.xiZeros_summable_divisor_inv_sq
  have h2 := xiZeros_summable_shift c
  refine Summable.of_norm_bounded ((h1.add h2).mul_left (‖c‖ / 2)) fun u => ?_
  have hm : (0:ℝ) ≤ xiDivisor u.val := by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos u.2))
  have hu := zero_ne_zero' u
  have hcu := ne_of_xi_ne hc u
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

lemma re_inv_sub (c u : ℂ) (h : c - u ≠ 0) : (1 / (c - u)).re = (c.re - u.re) / ‖c - u‖ ^ 2 := by
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]; simp

/-- **The Poisson formula, unconditional**: `Re (ξ'/ξ)(s) = Σ_ρ m_ρ (σ − β)/|s − ρ|²` wherever `ξ(s) ≠ 0`. -/
theorem re_logDeriv_xi_poisson {s : ℂ} (hs : xi s ≠ 0) :
    (logDeriv xi s).re = ∑' u : XiZeros, (xiDivisor u.val : ℝ) * ((s.re - u.val.re) / ‖s - u.val‖ ^ 2) := by
  obtain ⟨t₁, ht₁⟩ := exists_line_nonzero
  set s₁ : ℂ := 1 / 2 + t₁ * I with hs₁def
  obtain ⟨B, hB⟩ := RH.Thesis.Xi.logDeriv_xi_eq_add_tsum
  have hF := summable_hadamard hs
  have hF₁ := summable_hadamard ht₁
  have hdiff : logDeriv xi s - logDeriv xi s₁ = ∑' u : XiZeros,
      ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val) + 1 / u.val)) := by
    rw [hB s hs, hB s₁ ht₁, hF.tsum_sub hF₁]; ring
  have hline := re_logDeriv_xi_on_line t₁
  set A : XiZeros → ℝ := fun u => (xiDivisor u.val : ℝ) * ((s.re - u.val.re) / ‖s - u.val‖ ^ 2)
  set C : XiZeros → ℝ := fun u => (xiDivisor u.val : ℝ) * ((s₁.re - u.val.re) / ‖s₁ - u.val‖ ^ 2)
  have hterm : ∀ u : XiZeros, ((xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)
      - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val) + 1 / u.val)).re = A u - C u := by
    intro u
    have e : (xiDivisor u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val) + 1 / u.val)
        = (xiDivisor u.val : ℂ) * (1 / (s - u.val)) - (xiDivisor u.val : ℂ) * (1 / (s₁ - u.val)) := by ring
    rw [e, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      re_inv_sub _ _ (ne_of_xi_ne hs u), re_inv_sub _ _ (ne_of_xi_ne ht₁ u)]
    simp only [A, C, zero_mul, sub_zero]
  have hbound : ∀ c : ℂ, Summable (fun u : XiZeros => (xiDivisor u.val : ℝ) * ((c.re - u.val.re) / ‖c - u.val‖ ^ 2)) := by
    intro c
    refine Summable.of_norm_bounded ((xiZeros_summable_shift c).mul_left (|c.re| + 1)) fun u => ?_
    have hm : (0:ℝ) ≤ xiDivisor u.val := by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos u.2))
    obtain ⟨hb0, hb1⟩ := zero_re_bounds u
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
      rw [hv, xiDivisor_reflect]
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
lemma logDeriv_near_zero {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (h0 : f ρ = 0)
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
lemma re_logDeriv_neg_left {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (h0 : f ρ = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), f (ρ - (ε:ℂ)) ≠ 0 ∧ (logDeriv f (ρ - (ε:ℂ))).re < 0 := by
  obtain ⟨n, hn, g, hg, hgρ, hev⟩ := logDeriv_near_zero hf h0 hne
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
theorem riemannHypothesis_of_re_logDeriv_xi_nonneg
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
  have hev := re_logDeriv_neg_left han hx hne
  have hstrip : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 1 / 2 < (s - (ε:ℂ)).re := by
    have : Set.Ioo (0:ℝ) (s.re - 1 / 2) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with ε hε
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hε.2]
  obtain ⟨ε, ⟨hne', hneg⟩, hre⟩ := (hev.and hstrip).exists
  have := h (s - (ε:ℂ)) hre hne'
  linarith


/-- **The edge**: for `Re s ≥ 1`, `Re (ξ'/ξ) ≥ 0`, unconditionally (every zero has `β < 1`). -/
theorem re_logDeriv_xi_nonneg_of_one_le {s : ℂ} (hs : 1 ≤ s.re) (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_poisson hx]
  refine tsum_nonneg fun u => mul_nonneg (by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos u.2)))
    (div_nonneg ?_ (by positivity))
  linarith [(zero_re_bounds u).2]

/-- **RH ⟹ positivity right of `½`.** -/
theorem re_logDeriv_xi_nonneg_of_rh (hRH : _root_.RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hx : xi s ≠ 0) :
    0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_poisson hx]
  refine tsum_nonneg fun u => mul_nonneg (by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos u.2)))
    (div_nonneg ?_ (by positivity))
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff u.val).mp u.2
  have hhalf : u.val.re = 1 / 2 := by
    refine hRH u.val hz ?_ ?_
    · rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith
    · intro h; rw [h] at h1; simp at h1
  linarith

/-- **Lagarias's criterion, both directions, in Lean**: Mathlib's RH holds iff `Re (ξ'/ξ) ≥ 0` wherever `ξ ≠ 0` on
`Re s > ½`. With `re_logDeriv_xi_on_line` (`= 0` on the line) and the edge `Re s ≥ 1` (unconditional), RH is the
statement that the region of positivity descends from `1` to `½`. -/
theorem rh_iff_re_logDeriv_xi_nonneg :
    _root_.RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re :=
  ⟨fun h _ hs hx => re_logDeriv_xi_nonneg_of_rh h hs hx, riemannHypothesis_of_re_logDeriv_xi_nonneg⟩


/-- **The strip moves with the zero-free region**: if no zero of `ξ` has `Re ρ > θ`, then `Re (ξ'/ξ) ≥ 0` on `Re s ≥ θ`. -/
theorem re_logDeriv_xi_nonneg_of_zeroFree {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {s : ℂ} (hs : θ ≤ s.re)
    (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_poisson hx]
  refine tsum_nonneg fun u => mul_nonneg (by exact_mod_cast (le_trans zero_le_one (xiDivisor_pos u.2)))
    (div_nonneg ?_ (by positivity))
  linarith [hθ u]

/-- **And conversely**: positivity on `Re s > θ` (`θ ≥ ½`) forces the zero-free region `Re ρ ≤ θ`. -/
theorem zeroFree_of_re_logDeriv_xi_nonneg {θ : ℝ}
    (h : ∀ s : ℂ, θ < s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) (u : XiZeros) : u.val.re ≤ θ := by
  by_contra hlt
  push_neg at hlt
  have hev := re_logDeriv_neg_left (xi_analyticAt u.val) u.2 (xi_not_eventually_zero u.val)
  have hstrip : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), θ < (u.val - (ε:ℂ)).re := by
    have : Set.Ioo (0:ℝ) (u.val.re - θ) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with ε hε
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hε.2]
  obtain ⟨ε, ⟨hne', hneg⟩, hre⟩ := (hev.and hstrip).exists
  linarith [h _ hre hne']


/-! ## The fold door is the strip squeeze, `θ = D/4` -/

/-- The fold door's rung function `M_D(w) = ζ(w) ζ(w − D/2 + 1)` (copied from `fold_door/FoldDoor.lean`). -/
noncomputable def rungM (D : ℝ) (w : ℂ) : ℂ := riemannZeta w * riemannZeta (w - (D : ℂ) / 2 + 1)

/-- No zero of `M_D` on its midpoint line `Re w = D/4`. -/
def RungDefinite (D : ℝ) : Prop := ∀ t : ℝ, rungM D ((D : ℂ) / 4 + t * I) ≠ 0

/-- **Definite rungs above `D` are the zero-free region above `D/4`.** -/
theorem zeroFree_of_rungs {D : ℝ} (hD : ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D') (u : XiZeros) :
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
theorem re_logDeriv_xi_nonneg_of_rungs {D : ℝ} (hD : ∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D')
    {s : ℂ} (hs : D / 4 ≤ s.re) (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re :=
  re_logDeriv_xi_nonneg_of_zeroFree (zeroFree_of_rungs hD) hs hx

/-- **All rungs in `(2, 4]` definite ⟹ RH**, through positivity (`D → 2` is `θ → ½`). -/
theorem riemannHypothesis_of_all_rungs (hD : ∀ D' : ℝ, 2 < D' → D' ≤ 4 → RungDefinite D') :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_re_logDeriv_xi_nonneg fun s hs hx =>
    re_logDeriv_xi_nonneg_of_rungs hD (by linarith) hx


/-- `ζ` has no zero on the line `Re s = 0`. -/
lemma riemannZeta_ne_zero_re_zero (t : ℝ) : riemannZeta (t * I) ≠ 0 := by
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
theorem rungDefinite_four : RungDefinite 4 := by
  intro t
  unfold rungM
  have e1 : ((4:ℝ) : ℂ) / 4 + t * I = 1 + t * I := by push_cast; ring
  have e2 : (1 + t * I) - ((4:ℝ) : ℂ) / 2 + 1 = t * I := by push_cast; ring
  rw [e1, e2]
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re (by simp)) (riemannZeta_ne_zero_re_zero t)

/-- **Conversely, a zero-free region above `θ` makes every rung `D ∈ (4θ, 4]` definite.** -/
theorem rungDefinite_of_zeroFree {θ : ℝ} (hθ : ∀ u : XiZeros, u.val.re ≤ θ) {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4)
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
      rw [hv]; exact riemannZeta_ne_zero_re_zero _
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
theorem rungs_iff_zeroFree {D : ℝ} (h2 : 2 ≤ D) (h4 : D ≤ 4) :
    (∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D') ↔ ∀ u : XiZeros, u.val.re ≤ D / 4 := by
  constructor
  · exact zeroFree_of_rungs
  · intro hθ D' hD' h4'
    exact rungDefinite_of_zeroFree hθ (by linarith) h4' (by linarith)


/-! ## OpenAI's zero-free strip, imported as a named hypothesis

`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (openai-math, `lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean`,
Lean v4.34.1, standard axioms there) states exactly `OAIZeroFree`. It is not built in this repository (toolchain v4.33.1). -/

def OAIZeroFree : Prop := ∀ s : ℂ, (41999 / 48000 : ℝ) < s.re → riemannZeta s ≠ 0

lemma zeroFree_of_OAI (h : OAIZeroFree) (u : XiZeros) : u.val.re ≤ 41999 / 48000 := by
  by_contra hlt; push_neg at hlt
  exact h u.val hlt ((xi_zero_iff u.val).mp u.2).1

/-- **With OpenAI's strip: every rung `D ∈ (4·41999/48000, 4]` is definite.** -/
theorem rungs_definite_of_OAI (h : OAIZeroFree) {D : ℝ} (hD : 4 * (41999 / 48000) < D) (h4 : D ≤ 4) :
    RungDefinite D :=
  rungDefinite_of_zeroFree (zeroFree_of_OAI h) (by linarith) h4 hD

/-- **With OpenAI's strip: `Re (ξ'/ξ) ≥ 0` on `Re s ≥ 41999/48000`.** -/
theorem re_logDeriv_xi_nonneg_of_OAI (h : OAIZeroFree) {s : ℂ} (hs : (41999 / 48000 : ℝ) ≤ s.re)
    (hx : xi s ≠ 0) : 0 ≤ (logDeriv xi s).re :=
  re_logDeriv_xi_nonneg_of_zeroFree (zeroFree_of_OAI h) hs hx


/-! ## The collapse ladder: `θ_D = 1 − 1/D` (D = 8: 7/8, OpenAI; D = 4: 3/4, Bridge Step A; D = 2: ½, RH) -/

/-- Zero-free boundary at lattice rung `D`. -/
def CollapseRung (D : ℝ) : Prop := ∀ u : XiZeros, u.val.re ≤ 1 - 1 / D

/-- Each collapse rung gives positivity of `Re (ξ'/ξ)` on `Re s ≥ 1 − 1/D` and definiteness of the fold rungs above `4 − 4/D`. -/
theorem collapseRung_consequences {D : ℝ} (hD : 2 ≤ D) (h : CollapseRung D) :
    (∀ s : ℂ, 1 - 1 / D ≤ s.re → xi s ≠ 0 → 0 ≤ (logDeriv xi s).re) ∧
    (∀ D' : ℝ, 4 - 4 / D < D' → D' ≤ 4 → RungDefinite D') := by
  have hD0 : 0 < D := by linarith
  refine ⟨fun s hs hx => re_logDeriv_xi_nonneg_of_zeroFree h hs hx, fun D' h1 h4 => ?_⟩
  have h4D : 4 / D ≤ 2 := by rw [div_le_iff₀ hD0]; linarith
  have e : 4 * (1 - 1 / D) = 4 - 4 / D := by ring
  exact rungDefinite_of_zeroFree h (by linarith) h4 (by rw [e]; exact h1)

/-- **The bottom of the collapse is RH**: the rung `D = 2` is Mathlib's Riemann Hypothesis. -/
theorem riemannHypothesis_of_collapseRung_two (h : CollapseRung 2) : _root_.RiemannHypothesis := by
  apply riemannHypothesis_of_re_logDeriv_xi_nonneg
  intro s hs hx
  exact (collapseRung_consequences (le_refl 2) h).1 s (by norm_num; linarith) hx

/-- OpenAI's strip is (slightly more than) the `D = 8` rung. -/
theorem collapseRung_eight_of_OAI (h : OAIZeroFree) : CollapseRung 8 := by
  intro u; have := zeroFree_of_OAI h u; norm_num at this ⊢; linarith


/-! ## On the line: `Ξ(t) = ξ(½ + it)` is real, and its sign changes are zeros on the line -/

/-- **`ξ` is real on the critical line.** -/
theorem xi_line_real (t : ℝ) : (xi (1 / 2 + t * I)).im = 0 := by
  have h1 : starRingEnd ℂ (1 / 2 + (t : ℂ) * I) = 1 - (1 / 2 + t * I) := by
    apply Complex.ext <;> simp; norm_num
  have h := xi_conj (1 / 2 + t * I)
  rw [h1, xi_one_sub'] at h
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-- The real function `Ξ(t) := Re ξ(½ + it)`. -/
noncomputable def XiLine (t : ℝ) : ℝ := (xi (1 / 2 + t * I)).re

lemma xi_line_eq (t : ℝ) : xi (1 / 2 + t * I) = (XiLine t : ℂ) := by
  apply Complex.ext
  · simp [XiLine]
  · rw [xi_line_real]; simp

lemma continuous_XiLine : Continuous XiLine :=
  Complex.continuous_re.comp (xi_differentiable.continuous.comp (by fun_prop))

/-- **A sign change of `Ξ` is a zero of `ζ` on the critical line.** -/
theorem zero_on_line_of_sign_change {a b : ℝ} (hab : a ≤ b) (hs : XiLine a * XiLine b ≤ 0) :
    ∃ t ∈ Set.Icc a b, xi (1 / 2 + t * I) = 0 ∧ (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by
  have hc : ContinuousOn XiLine (Set.Icc a b) := continuous_XiLine.continuousOn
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
  exact ⟨t, ht, by rw [xi_line_eq, h0]; simp, by simp⟩


/-! ## The on-line count as a Poisson boundary limit

Integrating `re_logDeriv_xi_poisson` over `τ ∈ [−T, T]` gives, zero by zero, the Cauchy (Poisson) mass
`m_ρ·[arctan((T − γ)/(σ − β)) − arctan((−T − γ)/(σ − β))]`. As `σ → ½⁺` a zero on the line counts `π` (its Cauchy
bump collapses to `π δ_γ`) and an off-line pair `ρ, 1 − ρ̄` cancels: the Poisson sum tends to `π · N₀(T)`. -/

open Real in
/-- One zero's Cauchy mass on `[−T, T]` at abscissa `σ`. -/
noncomputable def arcW (σ T : ℝ) (u : ℂ) : ℝ :=
  Real.arctan ((T - u.im) / (σ - u.re)) - Real.arctan ((-T - u.im) / (σ - u.re))

lemma abs_arctan_le' (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy => by
    have h0 : 0 ≤ Real.arctan y := Real.arctan_nonneg.mpr hy
    have := Real.le_tan h0 (Real.arctan_lt_pi_div_two y)
    rwa [Real.tan_arctan] at this
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]; exact key x hx
  · rw [abs_of_nonpos (Real.arctan_le_zero.mpr hx), abs_of_nonpos hx, ← Real.arctan_neg]
    exact key (-x) (by linarith)

lemma abs_arcW_le_pi (σ T : ℝ) (u : ℂ) : |arcW σ T u| ≤ Real.pi := by
  unfold arcW
  have := Real.arctan_lt_pi_div_two ((T - u.im) / (σ - u.re))
  have := Real.neg_pi_div_two_lt_arctan ((T - u.im) / (σ - u.re))
  have := Real.arctan_lt_pi_div_two ((-T - u.im) / (σ - u.re))
  have := Real.neg_pi_div_two_lt_arctan ((-T - u.im) / (σ - u.re))
  rw [abs_le]; constructor <;> linarith

/-- Far from the window the mass is small: for `T² < γ²` and `|σ − β| ≤ 1`, `|arcW| ≤ 2T/(γ² − T²)`. -/
lemma abs_arcW_le_far {σ T : ℝ} (hT : 0 < T) {u : ℂ} (hγ : T ^ 2 < u.im ^ 2) (hw : |σ - u.re| ≤ 1) :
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
  refine (abs_arctan_le' _).trans ?_
  have hden : 0 < w ^ 2 + (u.im ^ 2 - T ^ 2) := by positivity
  rw [abs_div, abs_of_pos hden, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * T)]
  rw [div_le_div_iff₀ hden hD]
  have h1 := mul_le_mul_of_nonneg_right hw hD.le
  nlinarith [sq_nonneg w, hT]

/-- **Uniform domination**: for `σ ∈ (½, 1)` and every zero, `|arcW σ T ρ| ≤ C/‖ρ‖²`. -/
lemma abs_arcW_le_inv_sq {T : ℝ} (hT : 0 < T) {σ : ℝ} (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1) (u : XiZeros) :
    |arcW σ T u.val| ≤ (6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)) / ‖u.val‖ ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := zero_re_bounds u
  have hn : ‖u.val‖ ^ 2 = u.val.re ^ 2 + u.val.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : 0 < ‖u.val‖ ^ 2 := by have := zero_ne_zero' u; positivity
  have hw : |σ - u.val.re| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
  set R := 2 * T + 1
  rw [le_div_iff₀ hpos]
  rcases lt_or_ge |u.val.im| R with hR | hR
  · have hb := abs_arcW_le_pi σ T u.val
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
    have hb := abs_arcW_le_far hT hTγ hw
    have hD : 0 < u.val.im ^ 2 - T ^ 2 := by linarith
    have hnorm : ‖u.val‖ ^ 2 ≤ 2 * u.val.im ^ 2 := by rw [hn]; nlinarith
    have h34 : 3 / 4 * u.val.im ^ 2 ≤ u.val.im ^ 2 - T ^ 2 := by nlinarith
    calc |arcW σ T u.val| * ‖u.val‖ ^ 2 ≤ 2 * T / (u.val.im ^ 2 - T ^ 2) * (2 * u.val.im ^ 2) :=
          mul_le_mul hb hnorm hpos.le (by positivity)
      _ ≤ 6 * T := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hD]; nlinarith
      _ ≤ _ := by nlinarith [Real.pi_pos]

/-- The pointwise boundary value of one zero's mass. -/
noncomputable def arcLim (T : ℝ) (u : ℂ) : ℝ :=
  if u.re = 1 / 2 then (if |u.im| < T then Real.pi else 0) else arcW (1 / 2) T u

lemma tendsto_div_nhdsGT_half {c : ℝ} (hc : 0 < c) :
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

lemma tendsto_div_nhdsGT_half_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun σ : ℝ => c / (σ - 1 / 2)) (𝓝[>] (1 / 2)) atBot := by
  have := tendsto_neg_atTop_atBot.comp (tendsto_div_nhdsGT_half (c := -c) (by linarith))
  simpa [Function.comp_def, neg_div] using this

lemma tendsto_arctan_top' : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
  Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

lemma tendsto_arctan_bot' : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
  Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds

/-- **Each zero's boundary value**: on the line its mass tends to `π·[|γ| < T]`; off the line, to its value at `½`. -/
lemma tendsto_arcW {T : ℝ} (hT : 0 < T) (u : ℂ) (hline : u.re = 1 / 2 → |u.im| ≠ T) :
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
      have := (tendsto_arctan_top'.comp (tendsto_div_nhdsGT_half ha)).sub
        (tendsto_arctan_bot'.comp (tendsto_div_nhdsGT_half_neg hb))
      rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at this; exact this
    · rw [if_neg (by linarith)]
      rcases le_or_gt 0 u.im with h0 | h0
      · rw [abs_of_nonneg h0] at hgt
        have := (tendsto_arctan_bot'.comp (tendsto_div_nhdsGT_half_neg (c := T - u.im) (by linarith))).sub
          (tendsto_arctan_bot'.comp (tendsto_div_nhdsGT_half_neg (c := -T - u.im) (by linarith)))
        rw [show -(Real.pi / 2) - -(Real.pi / 2) = (0 : ℝ) by ring] at this; exact this
      · rw [abs_of_neg h0] at hgt
        have := (tendsto_arctan_top'.comp (tendsto_div_nhdsGT_half (c := T - u.im) (by linarith))).sub
          (tendsto_arctan_top'.comp (tendsto_div_nhdsGT_half (c := -T - u.im) (by linarith)))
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
lemma arcW_half_reflect (T : ℝ) (u : ℂ) : arcW (1 / 2) T (1 - starRingEnd ℂ u) = -arcW (1 / 2) T u := by
  unfold arcW
  have hre : (1 - starRingEnd ℂ u).re = 1 - u.re := by simp
  have him : (1 - starRingEnd ℂ u).im = u.im := by simp
  rw [hre, him, show (1 / 2 : ℝ) - (1 - u.re) = -((1 / 2 : ℝ) - u.re) by ring, div_neg, div_neg,
    Real.arctan_neg, Real.arctan_neg]
  ring

/-- **The on-line count as a Poisson boundary limit.** The Cauchy (Poisson) masses of the zeros of `ξ` on
`[−T, T]`, summed with multiplicity, tend as `σ → ½⁺` to `π` times the number of zeros on the critical line
with `|γ| < T`: on-line zeros count `π` each, and every off-line pair `ρ, 1 − ρ̄` cancels. -/
theorem tendsto_poisson_count {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ => ∑' u : XiZeros, (xiDivisor u.val : ℝ) * arcW σ T u.val) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * ∑' u : XiZeros,
        if u.val.re = 1 / 2 ∧ |u.val.im| < T then (xiDivisor u.val : ℝ) else 0)) := by
  set C := 6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)
  set bound : XiZeros → ℝ := fun u => C * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2)
  have hsum : Summable bound := xiZeros_summable_divisor_inv_sq.mul_left C
  have hm : ∀ u : XiZeros, (0 : ℝ) ≤ xiDivisor u.val := fun u => by
    have := xiDivisor_pos u.2; exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val)
  have hpos : ∀ u : XiZeros, 0 < ‖u.val‖ ^ 2 := fun u => by have := zero_ne_zero' u; positivity
  have hdom : ∀ᶠ σ in 𝓝[>] (1 / 2 : ℝ), ∀ u : XiZeros,
      ‖(xiDivisor u.val : ℝ) * arcW σ T u.val‖ ≤ bound u := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with σ hσ u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm u)]
    have := abs_arcW_le_inv_sq hT hσ u
    calc (xiDivisor u.val : ℝ) * |arcW σ T u.val|
        ≤ (xiDivisor u.val : ℝ) * (C / ‖u.val‖ ^ 2) := mul_le_mul_of_nonneg_left this (hm u)
      _ = bound u := by simp only [bound]; ring
  have hlim : ∀ u : XiZeros, Tendsto (fun σ => (xiDivisor u.val : ℝ) * arcW σ T u.val) (𝓝[>] (1 / 2))
      (𝓝 ((xiDivisor u.val : ℝ) * arcLim T u.val)) :=
    fun u => (tendsto_arcW hT u.val (hline u)).const_mul _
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
      have hdiv : xiDivisor (reflZ u).val = xiDivisor u.val := xiDivisor_reflect u.val
      simp only [F]
      by_cases hβ : u.val.re = 1 / 2
      · have : (reflZ u).val.re = 1 / 2 := by rw [hre, hβ]; norm_num
        simp [hβ, this]
      · have : ¬ (reflZ u).val.re = 1 / 2 := by rw [hre]; intro h; exact hβ (by linarith)
        simp only [hβ, this, if_false, hdiv, arcLim]
        have hval : (reflZ u).val = 1 - starRingEnd ℂ u.val := rfl
        rw [hval, arcW_half_reflect]; ring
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
lemma integral_cauchy_term (w γ T : ℝ) :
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

lemma integral_abs_cauchy_term (w γ T : ℝ) (hT : 0 ≤ T) :
    ∫ τ in (-T)..T, |w / (w ^ 2 + (τ - γ) ^ 2)| =
      |Real.arctan ((T - γ) / w) - Real.arctan ((-T - γ) / w)| := by
  have habs : ∀ τ, |w / (w ^ 2 + (τ - γ) ^ 2)| = |w| / (|w| ^ 2 + (τ - γ) ^ 2) := fun τ => by
    rw [abs_div, sq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2 + (τ - γ) ^ 2)]
  simp_rw [habs]
  rw [integral_cauchy_term]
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
theorem integral_re_logDeriv_xi {σ T : ℝ} (hT : 0 < T) (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hseg : ∀ τ : ℝ, τ ∈ Set.uIcc (-T) T → xi (σ + τ * I) ≠ 0) :
    ∫ τ in (-T)..T, (logDeriv xi (σ + τ * I)).re =
      ∑' u : XiZeros, (xiDivisor u.val : ℝ) * arcW σ T u.val := by
  set f : XiZeros → ℝ → ℝ := fun u τ =>
    (xiDivisor u.val : ℝ) * ((σ - u.val.re) / ((σ - u.val.re) ^ 2 + (τ - u.val.im) ^ 2))
  have hpt : Set.EqOn (fun τ : ℝ => (logDeriv xi (σ + τ * I)).re) (fun τ => ∑' u, f u τ) (Set.uIcc (-T) T) := by
    intro τ hτ
    simp only [f]
    rw [re_logDeriv_xi_poisson (hseg τ hτ)]
    refine tsum_congr fun u => ?_
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have hn : ‖(σ : ℂ) + τ * I - u.val‖ ^ 2 = (σ - u.val.re) ^ 2 + (τ - u.val.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hre, hn]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_of_le (by linarith)]
  have hm : ∀ u : XiZeros, (0 : ℝ) ≤ xiDivisor u.val := fun u => by
    have := xiDivisor_pos u.2; exact_mod_cast (by omega : (0 : ℤ) ≤ xiDivisor u.val)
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
    rw [intervalIntegral.integral_const_mul, integral_cauchy_term]; rfl
  have hnorm : ∀ u, ∫⁻ τ in Set.Ioc (-T) T, ‖f u τ‖ₑ =
      ENNReal.ofReal ((xiDivisor u.val : ℝ) * |arcW σ T u.val|) := fun u => by
    rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hint u)]
    congr 1
    rw [← intervalIntegral.integral_of_le (by linarith)]
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm u)]
    rw [intervalIntegral.integral_const_mul, integral_abs_cauchy_term _ _ _ hT.le]; rfl
  set C := 6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)
  have hsum : Summable fun u : XiZeros => (xiDivisor u.val : ℝ) * |arcW σ T u.val| := by
    refine Summable.of_nonneg_of_le (fun u => mul_nonneg (hm u) (abs_nonneg _)) (fun u => ?_)
      (xiZeros_summable_divisor_inv_sq.mul_left C)
    have := abs_arcW_le_inv_sq hT hσ u
    calc (xiDivisor u.val : ℝ) * |arcW σ T u.val| ≤ (xiDivisor u.val : ℝ) * (C / ‖u.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left this (hm u)
      _ = C * ((xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2) := by ring
  have : Countable XiZeros := xiZeros_countable
  rw [MeasureTheory.integral_tsum hmeas ?_]
  · exact tsum_congr hval
  · simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hm u) (abs_nonneg _)) hsum]
    exact ENNReal.ofReal_ne_top


/-- Near the critical line the vertical segments are zero-free: only finitely many zeros lie in
`[½, 1] × [−T, T]`, so for `σ` close enough to `½` the segment `Re s = σ`, `|Im s| ≤ T` misses all of them. -/
lemma eventually_segment_zeroFree (T : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2 : ℝ), ∀ τ : ℝ, τ ∈ Set.uIcc (-T) T → xi ((σ : ℂ) + τ * I) ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := exists_line_nonzero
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
theorem tendsto_integral_re_logDeriv_xi {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * ∑' u : XiZeros,
        if u.val.re = 1 / 2 ∧ |u.val.im| < T then (xiDivisor u.val : ℝ) else 0)) := by
  refine (tendsto_poisson_count hT hline).congr' ?_
  filter_upwards [eventually_segment_zeroFree T, Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)]
    with σ hseg hσ
  exact (integral_re_logDeriv_xi hT hσ hseg).symm


/-! # Counting the zeros on the line against all the zeros

`N(T)` counts the zeros of `ξ` (with multiplicity) in the box `[−1, 2] × [−T, T]`, `N₀(T)` those on `Re s = ½`.
RH says the zeros are exactly the ones on the line: `RH ⟺ ∀ T, N₀(T) = N(T)`. By the argument principle
(`RH.ArgumentPrinciple`) `N(T)` is the boundary integral of `ξ′/ξ` whenever the boundary avoids the zeros. -/

open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

namespace RH.LineCount

/-- The lower-left and upper-right corners of the height-`T` box. -/
def boxLo (T : ℝ) : ℂ := -1 + (-T : ℝ) * I
def boxHi (T : ℝ) : ℂ := 2 + (T : ℝ) * I

theorem xi_ne_zero_somewhere : ∃ s, xi s ≠ 0 := by
  refine ⟨2, fun h => ?_⟩
  obtain ⟨-, -, h1⟩ := (xi_zero_iff 2).mp h
  norm_num at h1

/-- The zeros of `ξ` in the height-`T` box, a finite set. -/
noncomputable def boxZeros (T : ℝ) : Finset ℂ :=
  (finite_zeros_rect xi_differentiable xi_ne_zero_somewhere (boxLo T) (boxHi T)).toFinset

/-- `N(T)`: all zeros of `ξ` in the box, with multiplicity. -/
noncomputable def N (T : ℝ) : ℕ := ∑ ρ ∈ boxZeros T, analyticOrderNatAt xi ρ

/-- `N₀(T)`: the zeros on the critical line, with multiplicity. -/
noncomputable def N₀ (T : ℝ) : ℕ := ∑ ρ ∈ (boxZeros T).filter (fun ρ => ρ.re = 1 / 2), analyticOrderNatAt xi ρ

theorem N₀_le_N (T : ℝ) : N₀ T ≤ N T :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- At a zero of `ξ` the order is a positive natural number (`ξ` is entire and not identically zero). -/
theorem analyticOrderNatAt_xi_pos {ρ : ℂ} (h : xi ρ = 0) : 0 < analyticOrderNatAt xi ρ := by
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

theorem mem_boxZeros {T : ℝ} {ρ : ℂ} : ρ ∈ boxZeros T ↔ ρ ∈ rect (boxLo T) (boxHi T) ∧ xi ρ = 0 := by
  simp [boxZeros]

/-- **The count reduction**: RH holds iff, at every height, the zeros on the line are all the zeros. -/
theorem riemannHypothesis_iff_count : _root_.RiemannHypothesis ↔ ∀ T : ℝ, N₀ T = N T := by
  constructor
  · intro hRH T
    unfold N₀ N
    congr 1
    refine Finset.filter_true_of_mem fun ρ hρ => ?_
    have hz := (mem_boxZeros.mp hρ).2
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
      refine mem_boxZeros.mpr ⟨?_, hxi⟩
      simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
      refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;>
        linarith [neg_abs_le s.im, le_abs_self s.im]
    have hoff : ¬ s.re = 1 / 2 := by intro h; linarith
    have hlt : N₀ T < N T := by
      unfold N₀ N
      rw [← Finset.sum_filter_add_sum_filter_not (boxZeros T) (fun ρ => ρ.re = 1 / 2)]
      have hpos : 0 < ∑ ρ ∈ (boxZeros T).filter (fun ρ => ¬ ρ.re = 1 / 2), analyticOrderNatAt xi ρ :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨s, Finset.mem_filter.mpr ⟨hmem, hoff⟩, analyticOrderNatAt_xi_pos hxi⟩
      omega
    exact absurd (hcount T) hlt.ne


/-- **`N(T)` by the argument principle**: when no zero of `ξ` lies on the box's boundary,
`N(T) = (2πi)⁻¹ ∮ ξ′/ξ`. -/
theorem N_eq_rectIntegral (T : ℝ) (hT : 0 ≤ T) (hbd : ∀ s ∈ bdry (boxLo T) (boxHi T), xi s ≠ 0) :
    (N T : ℂ) = (2 * π * I)⁻¹ * rectIntegral (fun s => 1 * logDeriv xi s) (boxLo T) (boxHi T) := by
  rw [two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable xi_ne_zero_somewhere
    (by simp [boxLo, boxHi]; norm_num) (by simp [boxLo, boxHi]; linarith) hbd (fun _ _ => differentiableAt_const _)]
  simp [N, boxZeros]


/-- Hardy's zeros, in increasing order: `t₀ > 0`, `t_{n+1} > t_n`, all with `ξ(½ + i t_n) = 0`. -/
noncomputable def hardySeq : ℕ → ℝ
  | 0 => Classical.choose (RH.Hardy.hardy_xiLine 0)
  | n + 1 => Classical.choose (RH.Hardy.hardy_xiLine (hardySeq n))

theorem hardySeq_zero_pos : 0 < hardySeq 0 := (Classical.choose_spec (RH.Hardy.hardy_xiLine 0)).1

theorem hardySeq_lt_succ (n : ℕ) : hardySeq n < hardySeq (n + 1) :=
  (Classical.choose_spec (RH.Hardy.hardy_xiLine (hardySeq n))).1

theorem hardySeq_strictMono : StrictMono hardySeq := strictMono_nat_of_lt_succ hardySeq_lt_succ

theorem xi_hardySeq (n : ℕ) : xi (1 / 2 + (hardySeq n : ℂ) * I) = 0 := by
  cases n with
  | zero => exact (Classical.choose_spec (RH.Hardy.hardy_xiLine 0)).2
  | succ n => exact (Classical.choose_spec (RH.Hardy.hardy_xiLine (hardySeq n))).2

/-- **Hardy, counted**: the zeros on the line, with multiplicity, are unbounded: `N₀(T) → ∞`. -/
theorem N₀_unbounded (M : ℕ) : M ≤ N₀ (hardySeq M) := by
  set T := hardySeq M
  set S : Finset ℂ := (Finset.range M).image fun k => (1 / 2 : ℂ) + (hardySeq k : ℂ) * I
  have hinj : Set.InjOn (fun k : ℕ => (1 / 2 : ℂ) + (hardySeq k : ℂ) * I) (Finset.range M) := by
    intro a _ b _ hab
    have := congrArg Complex.im hab
    simp at this
    exact hardySeq_strictMono.injective this
  have hcard : S.card = M := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : S ⊆ (boxZeros T).filter (fun ρ => ρ.re = 1 / 2) := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    have hkM : hardySeq k < T := hardySeq_strictMono (Finset.mem_range.mp hk)
    have hk0 : 0 < hardySeq k := lt_of_lt_of_le hardySeq_zero_pos (hardySeq_strictMono.monotone (Nat.zero_le k))
    refine Finset.mem_filter.mpr ⟨mem_boxZeros.mpr ⟨?_, xi_hardySeq k⟩, by simp⟩
    simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  calc M = ∑ ρ ∈ S, 1 := by simp [hcard]
    _ ≤ ∑ ρ ∈ S, analyticOrderNatAt xi ρ := Finset.sum_le_sum fun ρ hρ => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hρ
        exact analyticOrderNatAt_xi_pos (xi_hardySeq k)
    _ ≤ N₀ T := Finset.sum_le_sum_of_subset hsub


/-! ## The tie: `N₀(T)` is the Poisson boundary limit of `∫ Re ξ′/ξ` -/

theorem xi_order_ne_top (ρ : ℂ) : analyticOrderAt xi ρ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ xi Set.univ := fun s _ => xi_differentiable.analyticAt s
  obtain ⟨s₀, hs₀⟩ := xi_ne_zero_somewhere
  intro htop
  exact hs₀ (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ s₀))

/-- Mathlib's divisor of `ξ` is its analytic order. -/
theorem xiDivisor_eq_order (ρ : ℂ) : xiDivisor ρ = (analyticOrderNatAt xi ρ : ℤ) := by
  have han : AnalyticOnNhd ℂ xi Set.univ := fun s _ => xi_differentiable.analyticAt s
  unfold xiDivisor
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han (Set.mem_univ ρ)]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (xi_order_ne_top ρ)
  rw [analyticOrderNatAt, ← hn]
  simp

/-- **`N₀` as a sum over the zeros**: with no on-line zero at height exactly `±T`,
`N₀(T) = Σ_{ρ on the line, |γ| < T} m_ρ`. -/
theorem N₀_eq_tsum {T : ℝ} (hT : 0 ≤ T) (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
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
      refine Finset.mem_filter.mpr ⟨mem_boxZeros.mpr ⟨?_, hxi⟩, hc.1⟩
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
  obtain ⟨hrect, hxi⟩ := mem_boxZeros.mp hρbox
  have him : |ρ.im| ≤ T := by
    simp [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc] at hrect
    rw [abs_le]
    rcases hrect with ⟨-, h | h⟩ <;> constructor <;> linarith [h.1, h.2, hT]
  have hlt : |ρ.im| < T := lt_of_le_of_ne him (hline ⟨ρ, hxi⟩ hρre)
  rw [Set.indicator_of_mem (by simpa using hxi)]
  simp only [g, hρre, hlt, and_self, if_true, xiDivisor_eq_order]
  push_cast; rfl

/-- **Tied**: `∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ → π · N₀(T)` as `σ → ½⁺`. -/
theorem tendsto_integral_N₀ {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * N₀ T)) := by
  rw [N₀_eq_tsum hT.le hline]; exact tendsto_integral_re_logDeriv_xi hT hline

/-- An off-line zero in the box makes `N₀ < N`. -/
theorem N₀_lt_N_of_offline {T : ℝ} {s : ℂ} (hxi : xi s = 0) (hoff : s.re ≠ 1 / 2) (hs : |s.im| ≤ T) :
    N₀ T < N T := by
  obtain ⟨-, h0, h1⟩ := (xi_zero_iff s).mp hxi
  have hmem : s ∈ boxZeros T := by
    refine mem_boxZeros.mpr ⟨?_, hxi⟩
    simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
    refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith [abs_le.mp hs]
  unfold N₀ N
  rw [← Finset.sum_filter_add_sum_filter_not (boxZeros T) (fun ρ => ρ.re = 1 / 2)]
  have hpos : 0 < ∑ ρ ∈ (boxZeros T).filter (fun ρ => ¬ ρ.re = 1 / 2), analyticOrderNatAt xi ρ :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨s, Finset.mem_filter.mpr ⟨hmem, hoff⟩, analyticOrderNatAt_xi_pos hxi⟩
  omega

/-- Heights avoiding the on-line zeros exist above every level. -/
theorem exists_good_height (a : ℝ) : ∃ T : ℝ, a < T ∧ ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T := by
  set b := max a 0 + 1
  have hfin := (boxZeros b).finite_toSet
  set H : Set ℝ := (fun ρ : ℂ => |ρ.im|) '' (boxZeros b : Set ℂ)
  have hH : H.Finite := hfin.image _
  have hinf : (Set.Ioo (max a 0) b).Infinite := Set.Ioo_infinite (by simp [b])
  obtain ⟨T, hT, hTH⟩ := (hinf.diff hH).nonempty
  refine ⟨T, lt_of_le_of_lt (le_max_left _ _) hT.1, fun u hu heq => hTH ⟨u.val, ?_, heq⟩⟩
  refine mem_boxZeros.mpr ⟨?_, u.2⟩
  have hb : |u.val.im| ≤ b := by rw [heq]; exact hT.2.le
  simp only [rect, boxLo, boxHi, Complex.mem_reProdIm, Set.mem_uIcc]
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp <;> linarith [abs_le.mp hb]

/-- **RH as one identity of ξ′/ξ integrals.** RH holds iff for every height `T > 0` avoiding the on-line zeros,
the Poisson boundary limit of `∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ` at `σ → ½⁺` is `π · N(T)`, where `N(T)` counts every
zero in the box (by the argument principle, `N_eq_rectIntegral`, a contour integral of `ξ′/ξ`). -/
theorem riemannHypothesis_iff_poisson :
    _root_.RiemannHypothesis ↔ ∀ T : ℝ, 0 < T → (∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) →
      Tendsto (fun σ : ℝ => ∫ τ in (-T)..T, (logDeriv xi ((σ : ℂ) + τ * I)).re) (𝓝[>] (1 / 2))
        (𝓝 (Real.pi * N T)) := by
  constructor
  · intro hRH T hT hline
    rw [← (riemannHypothesis_iff_count.mp hRH T)]
    exact tendsto_integral_N₀ hT hline
  · intro h
    refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hζ => ?_
    have hs1 : s.re < 1 := by
      by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') hζ
    have hxi : xi s = 0 := (xi_zero_iff s).mpr ⟨hζ, by linarith, hs1⟩
    obtain ⟨T, hT, hline⟩ := exists_good_height (max |s.im| 0)
    have hT0 : 0 < T := lt_of_le_of_lt (le_max_right _ _) hT
    have heq : Real.pi * (N₀ T : ℝ) = Real.pi * N T :=
      tendsto_nhds_unique (tendsto_integral_N₀ hT0 hline) (h T hT0 hline)
    have hNN : (N₀ T : ℝ) = N T := mul_left_cancel₀ Real.pi_pos.ne' heq
    have hlt := N₀_lt_N_of_offline hxi (fun h => by linarith) (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hT))
    exact absurd (by exact_mod_cast hNN : N₀ T = N T) hlt.ne


end RH.LineCount
