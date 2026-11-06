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

#print axioms analyticAt_reflect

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

#print axioms xiDivisor_reflect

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

#print axioms xiZeros_summable_shift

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

#print axioms exists_line_nonzero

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

#print axioms re_logDeriv_xi_poisson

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

#print axioms re_logDeriv_xi_nonneg_of_one_le
#print axioms rh_iff_re_logDeriv_xi_nonneg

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

#print axioms re_logDeriv_xi_nonneg_of_zeroFree
#print axioms zeroFree_of_re_logDeriv_xi_nonneg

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

#print axioms zeroFree_of_rungs
#print axioms riemannHypothesis_of_all_rungs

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

#print axioms riemannZeta_ne_zero_re_zero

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

#print axioms rungDefinite_four
#print axioms rungs_iff_zeroFree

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

#print axioms rungs_definite_of_OAI
#print axioms re_logDeriv_xi_nonneg_of_OAI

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

#print axioms collapseRung_consequences
#print axioms riemannHypothesis_of_collapseRung_two
#print axioms collapseRung_eight_of_OAI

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

#print axioms xi_line_real
#print axioms zero_on_line_of_sign_change
