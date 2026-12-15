-- MOVED from intake/raw/plans_2026-11-05/hammer/XiLine.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Thesis_Xi_xi_conj
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Mathlib.Analysis.Calculus.Deriv.Star
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.NumberTheory.LSeries.Nonvanishing

-- Intake (not built), 2026-11-05: scratch file work_hammer/XiLine.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.XiLine; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.XiLine

/-! # ξ'/ξ has zero real part on the critical line (unconditional)

`ξ(1 − s) = ξ(s)` and `ξ(s̄) = conj ξ(s)` give `logDeriv ξ (1 − s) = −logDeriv ξ s` and
`logDeriv ξ (s̄) = conj (logDeriv ξ s)`; on `Re s = ½`, `1 − s = s̄`, so `logDeriv ξ s` is purely imaginary. -/

open RH.Thesis RH.Thesis.Xi Complex

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma deriv_xi_one_sub (s : ℂ) : deriv xi (1 - s) = -deriv xi s := by
  have h : (fun z => xi (1 - z)) = xi := funext xi_one_sub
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
    simp only [logDeriv_apply, deriv_xi_one_sub, xi_one_sub, neg_div]
  have h2 : logDeriv xi (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xi s) := by
    simp only [logDeriv_apply, deriv_xi_conj, xi_conj, map_div₀]
  rw [hcs, h1] at h2
  have := congrArg Complex.re h2
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

/-! ## Lagarias's direction: positivity of `Re ξ'/ξ` right of `½` forces RH (no Hadamard product needed) -/

open Filter Topology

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

lemma xi_zero_val : xi 0 = 1 / 2 := by unfold xi; simp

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
    have := hzero (Set.mem_univ 0); rw [xi_zero_val] at this; norm_num at this
  have hev := re_logDeriv_neg_left han hx hne
  have hstrip : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 1 / 2 < (s - (ε:ℂ)).re := by
    have : Set.Ioo (0:ℝ) (s.re - 1 / 2) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with ε hε
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hε.2]
  obtain ⟨ε, ⟨hne', hneg⟩, hre⟩ := (hev.and hstrip).exists
  have := h (s - (ε:ℂ)) hre hne'
  linarith

end RH.Plans.Hammer.XiLine
