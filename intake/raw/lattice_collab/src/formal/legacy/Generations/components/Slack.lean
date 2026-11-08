import Mathlib

/-!
# Using the slack: the weakest sieve target that still gives the Riemann hypothesis

`CompTarget` asks the compensated ratio to stay **bounded** on discs of radius `Ξ / log X`.
That is more than RH delivers: under RH the twisted sum `Σ_{n ≤ X} (Λ(n) - 1) n^{-1/2} cos(t log n)`
is only known to be `O(log² X)`, which allows `|compRatio| ≈ X^{cΞ}` on those discs. The bridge
never needed boundedness, only sub-polynomial growth. This file spends that slack.

* `abs_re_sub_half_le_of_twisted_bound` (**quantitative bridge**): if the twisted compensated sums
  at one height are `O(x^a)`, every nontrivial zero has `|Re ρ - 1/2| ≤ a`.
* `abs_re_sub_half_le_of_speed` (**speed exponent bounds the zeros**): if the compensated
  log-derivative on the line at one height (= `-2 Φ̃_X'(t)`, the compensated phase speed) is
  `O(X^a)` with `a > 0`, every nontrivial zero has `|Re ρ - 1/2| ≤ a`.
* `SpeedTarget`: at one height, the compensated speed is `O(X^a)` for every `a > 0`.
  `riemannHypothesis_of_speedTarget : SpeedTarget → RiemannHypothesis`.
* `SlackTarget`: at one height, `|compRatio X| ≤ X^a` within `Ξ_a / log X` of the line, for every
  `a > 0`. `speedTarget_of_slackTarget`, `slackTarget_of_compTarget`.

Chain: `CompTarget → SlackTarget → SpeedTarget → RiemannHypothesis`. Conversely RH gives the speed
`O(log² X)` (von Koch's `ψ(x) = x + O(√x log² x)` through the explicit formula, not formalized
here), so `SpeedTarget` is exactly as strong as RH: no stronger arithmetic is being asked for.
-/

open Complex Filter Topology Asymptotics Set ComplexConjugate

namespace Generations

/-! ### Reflection that keeps the distance to the line -/

lemma exists_zero_re_eq {ρ : ℂ} (hρ : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1))
    (h1 : ρ ≠ 1) (hre : ρ.re ≠ 1 / 2) :
    ∃ ρ', riemannZeta ρ' = 0 ∧ ρ' ≠ 1 ∧ ρ'.re - 1 / 2 = |ρ.re - 1 / 2| := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hρ; norm_num at hρ
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · refine ⟨1 - ρ, ?_, ?_, ?_⟩
    · have hG : Gammaℝ ρ ≠ 0 := by
        intro hG
        obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hG
        rcases n with _ | n
        · exact hρ0 (by simpa using hn)
        · exact htriv ⟨n, by rw [hn]; push_cast; ring⟩
      rw [riemannZeta_def_of_ne_zero hρ0, div_eq_zero_iff] at hρ
      have hΛ : completedRiemannZeta ρ = 0 := hρ.resolve_right hG
      have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
      rw [riemannZeta_def_of_ne_zero h1ρ, completedRiemannZeta_one_sub, hΛ, zero_div]
    · intro h; exact hρ0 (by linear_combination -h)
    · rw [abs_of_neg (by linarith)]; simp; ring
  · exact ⟨ρ, hρ, h1, by rw [abs_of_pos (by linarith)]⟩

/-! ### The quantitative bridge -/

/-- **Quantitative bridge.** If the twisted compensated sums at one height are `O(x^a)`, every
nontrivial zero of ζ lies in the strip `|Re ρ - 1/2| ≤ a`. -/
theorem abs_re_sub_half_le_of_twisted_bound (t : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : psum (symTwist (vonM - 1) t) =O[atTop] fun x => x ^ a)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1)) (h1 : ρ ≠ 1) :
    |ρ.re - 1 / 2| ≤ a := by
  by_contra hcon
  push_neg at hcon
  have hre : ρ.re ≠ 1 / 2 := by
    intro h'; rw [h', sub_self, abs_zero] at hcon; linarith
  obtain ⟨ρ', hz', h1', hdist⟩ := exists_zero_re_eq hρ htriv h1 hre
  have hlt := re_lt_one_of_zero hz'
  set w₀ : ℂ := ρ' - (1 / 2 + t * I) with hw₀def
  have hw₀ : w₀.re = ρ'.re - 1 / 2 := by simp [hw₀def]
  have hagt : a < w₀.re := by rw [hw₀, hdist]; exact hcon
  have ha2 : a < 1 / 2 := by linarith
  set g := symTwist (vonM - 1) t with hg
  set U : Set ℂ := {w | a < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt a).isPreconnected
  have hH : DifferentiableOn ℂ (mellinCont g) U := differentiableOn_mellinCont g h
  set Q : ℂ → ℂ := fun w =>
    zetaSing (1 / 2 + t * I + w) + zetaSing (1 / 2 - t * I + w) + mellinCont g w with hQ
  have hQd : DifferentiableOn ℂ Q U := by
    refine DifferentiableOn.add (DifferentiableOn.add ?_ ?_) hH
    · exact (differentiable_zetaSing.comp (differentiable_const _ |>.add differentiable_id))
        |>.differentiableOn
    · exact (differentiable_zetaSing.comp (differentiable_const _ |>.add differentiable_id))
        |>.differentiableOn
  have hV : ∀ w : ℂ, 1 / 2 < w.re → deriv (Ppair t) w = -Ppair t w * Q w := by
    intro w hw
    obtain ⟨h1, h2⟩ := re_shift_gt (t := t) hw
    have hs1 : LSeriesSummable (vonM - 1) (1 / 2 + t * I + w) :=
      (LSeriesSummable_vonM h1).sub (LSeriesSummable_one' h1)
    have hs2 : LSeriesSummable (vonM - 1) (1 / 2 - t * I + w) :=
      (LSeriesSummable_vonM h2).sub (LSeriesSummable_one' h2)
    have hL : LSeries g w = mellinCont g w :=
      LSeries_eq_mellinCont g ha h (by linarith) (LSeriesSummable_symTwist hs1 hs2)
    rw [deriv_Ppair hw, hQ]
    simp only
    rw [← hL, hg, LSeries_symTwist hs1 hs2,
      LSeries_sub (LSeriesSummable_vonM h1) (LSeriesSummable_one' h1),
      LSeries_sub (LSeriesSummable_vonM h2) (LSeriesSummable_one' h2)]
  have hext : EqOn (deriv (Ppair t)) (fun w => -Ppair t w * Q w) U := by
    have ha1 : AnalyticOnNhd ℂ (deriv (Ppair t)) U :=
      fun w _ => ((differentiable_Ppair t).analyticAt w).deriv
    have ha2 : AnalyticOnNhd ℂ (fun w => -Ppair t w * Q w) U :=
      (((differentiable_Ppair t).differentiableOn.neg).mul hQd).analyticOnNhd hUo
    have h1U : (1 : ℂ) ∈ U := by simp [hU]; linarith
    refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc h1U ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with w hw using hV w hw
  have hw₀U : w₀ ∈ U := hagt
  have hP0 : Ppair t w₀ = 0 := by
    have : 1 / 2 + t * I + w₀ = ρ' := by rw [hw₀def]; ring
    rw [Ppair, this, zetaReg_of_ne h1', hz', mul_zero, zero_mul]
  have hloc : ∀ᶠ w in 𝓝 w₀, Ppair t w = 0 := by
    refine eventually_eq_zero_of_deriv_eq_mul (q := fun w => -Q w)
      ((differentiable_Ppair t).analyticAt w₀)
      ((hQd.differentiableAt (hUo.mem_nhds hw₀U)).continuousAt.neg) ?_ hP0
    filter_upwards [hUo.mem_nhds hw₀U] with w hw
    rw [hext hw]; ring
  have hzero : EqOn (Ppair t) 0 U :=
    ((differentiable_Ppair t).differentiableOn.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc hw₀U hloc
  have h2U : (2 : ℂ) ∈ U := by simp [hU]; linarith
  have hP2 := hzero h2U
  simp only [Ppair, Pi.zero_apply] at hP2
  rcases mul_eq_zero.mp hP2 with h | h
  · exact zetaReg_ne_zero_of_one_le_re (by simp; norm_num) h
  · exact zetaReg_ne_zero_of_one_le_re (by simp; norm_num) h

/-! ### From the integers to the reals, and the logarithmic error terms -/

theorem psum_isBigO_rpow_of_nat (g : ℕ → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : (fun X : ℕ => psum g X) =O[atTop] fun X : ℕ => (X : ℝ) ^ a) :
    psum g =O[atTop] fun x : ℝ => x ^ a := by
  have h1 : (fun x : ℝ => psum g ((⌊x⌋₊ : ℕ) : ℝ)) =O[atTop]
      fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ) ^ a :=
    h.comp_tendsto tendsto_nat_floor_atTop
  have h2 : (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ) ^ a) =O[atTop] fun x : ℝ => x ^ a := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) ha
  have h3 : psum g = fun x : ℝ => psum g ((⌊x⌋₊ : ℕ) : ℝ) := by
    funext x; simp [psum]
  rw [h3]; exact h1.trans h2

lemma log_sq_isBigO_rpow {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => (1 + Real.log x) ^ 2) =O[atTop] fun x => x ^ a := by
  have hlo := (isLittleO_log_rpow_rpow_atTop 2 ha).isBigO
  refine (IsBigO.of_bound 4 ?_).trans hlo
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  nlinarith

lemma log_sq_isBigO_rpow_nat {a : ℝ} (ha : 0 < a) :
    (fun X : ℕ => (1 + Real.log X) ^ 2) =O[atTop] fun X : ℕ => (X : ℝ) ^ a :=
  (log_sq_isBigO_rpow ha).comp_tendsto tendsto_natCast_atTop_atTop

lemma const_isBigO_rpow_nat (c : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (fun _ : ℕ => c) =O[atTop] fun X : ℕ => (X : ℝ) ^ a := by
  refine IsBigO.of_bound ‖c‖ ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have : 1 ≤ (X : ℝ) ^ a := Real.one_le_rpow hX1 ha
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg c]

lemma eulerGap_isBigO_rpow_nat {s : ℂ} (hs : s.re = 1 / 2) {a : ℝ} (ha : 0 < a) :
    (fun X : ℕ => eulerGap X s) =O[atTop] fun X : ℕ => (X : ℝ) ^ a := by
  refine IsBigO.trans ?_ (log_sq_isBigO_rpow_nat ha)
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 1] with X _
  have hL0 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hg := norm_eulerGap_le X hs
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

/-! ### The compensated phase speed controls the zeros -/

/-- The twisted compensated sums inherit any power bound `a > 0` on the compensated speed. -/
theorem psum_comp_isBigO_of_speed {t a : ℝ} (ha : 0 < a)
    (h : (fun X : ℕ => logDeriv (compRatio X) (1 / 2 + t * I)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ a) :
    psum (symTwist (vonM - 1) t) =O[atTop] fun x => x ^ a := by
  refine psum_isBigO_rpow_of_nat _ ha.le ?_
  have hid : (fun X : ℕ => psum (symTwist (vonM - 1) t) X) =ᶠ[atTop] fun X : ℕ =>
      logDeriv (compRatio X) (1 / 2 + t * I) - logDeriv chiZ (1 / 2 + t * I) +
        eulerGap X (1 / 2 + t * I) + eulerGap X (1 / 2 - t * I) - 2 := by
    filter_upwards [eventually_ge_atTop 1] with X hX using psum_comp_identity hX t
  refine IsBigO.congr' ?_ hid.symm EventuallyEq.rfl
  exact ((((h.sub (const_isBigO_rpow_nat _ ha.le)).add (eulerGap_isBigO_rpow_nat (half_add_re t) ha)).add
    (eulerGap_isBigO_rpow_nat (half_sub_re t) ha)).sub (const_isBigO_rpow_nat _ ha.le))

/-- **The speed exponent bounds the zeros.** If at one height the compensated phase speed grows
at most like `X^a` (`a > 0`), every nontrivial zero of ζ satisfies `|Re ρ - 1/2| ≤ a`. -/
theorem abs_re_sub_half_le_of_speed {t a : ℝ} (ha : 0 < a)
    (h : (fun X : ℕ => logDeriv (compRatio X) (1 / 2 + t * I)) =O[atTop]
      fun X : ℕ => (X : ℝ) ^ a)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1)) (h1 : ρ ≠ 1) :
    |ρ.re - 1 / 2| ≤ a :=
  abs_re_sub_half_le_of_twisted_bound t ha.le (psum_comp_isBigO_of_speed ha h) hρ htriv h1

/-! ### The RH-strength targets -/

/-- **The speed target.** At one height `t`, the compensated phase speed (the log-derivative of
the compensated ratio on the line) grows slower than every power of the depth `X`. -/
def SpeedTarget : Prop :=
  ∃ t : ℝ, ∀ a : ℝ, 0 < a →
    (fun X : ℕ => logDeriv (compRatio X) (1 / 2 + t * I)) =O[atTop] fun X : ℕ => (X : ℝ) ^ a

/-- **The slack target.** At one height `t`, for every `a > 0` there is a radius `Ξ / log X`
within which the compensated ratio is at most `X^a`, at all late depths. -/
def SlackTarget : Prop :=
  ∃ t : ℝ, ∀ a : ℝ, 0 < a → ∃ Ξ : ℝ, 0 < Ξ ∧ ∀ᶠ X : ℕ in atTop, ∀ s : ℂ,
    ‖s - (1 / 2 + t * I)‖ ≤ Ξ / Real.log X → ‖compRatio X s‖ ≤ (X : ℝ) ^ a

/-- **THE BRIDGE AT RH STRENGTH: the speed target implies the Riemann hypothesis.** -/
theorem riemannHypothesis_of_speedTarget (h : SpeedTarget) : RiemannHypothesis := by
  intro ρ hρ htriv h1
  obtain ⟨t, ht⟩ := h
  by_contra hre
  have hpos : 0 < |ρ.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hre)
  have hle := abs_re_sub_half_le_of_speed (half_pos hpos) (ht _ (half_pos hpos)) hρ htriv h1
  linarith

lemma rpow_half_mul_log_isBigO {a : ℝ} (ha : 0 < a) :
    (fun X : ℕ => (X : ℝ) ^ (a / 2) * Real.log X) =O[atTop] fun X : ℕ => (X : ℝ) ^ a := by
  have hr : (fun x : ℝ => x ^ (a / 2) * Real.log x) =O[atTop] fun x : ℝ => x ^ a := by
    have h1 := (isBigO_refl (fun x : ℝ => x ^ (a / 2)) atTop).mul
      (isLittleO_log_rpow_atTop (half_pos ha)).isBigO
    refine h1.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]; ring_nf
  exact hr.comp_tendsto tendsto_natCast_atTop_atTop

/-- The slack target gives the speed target (Cauchy estimate on the shrinking discs). -/
theorem speedTarget_of_slackTarget (h : SlackTarget) : SpeedTarget := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun a ha => ?_⟩
  obtain ⟨Ξ, hΞ, hb⟩ := ht (a / 2) (half_pos ha)
  refine IsBigO.trans ?_ (rpow_half_mul_log_isBigO ha)
  refine IsBigO.of_bound (1 / Ξ) ?_
  have hlog : ∀ᶠ X : ℕ in atTop, 2 * Ξ < Real.log X :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 * Ξ)
  filter_upwards [hb, hlog] with X hX hL
  have hLpos : 0 < Real.log X := by linarith
  have hρ : 0 < Ξ / Real.log X := div_pos hΞ hLpos
  have hρ2 : Ξ / Real.log X < 1 / 2 := by rw [div_lt_iff₀ hLpos]; linarith
  have hd := norm_deriv_le_near_line (differentiableOn_compRatio X) hρ hρ2 hX
  rw [logDeriv_apply, norm_div, norm_compRatio_on_line X t, div_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc ‖deriv (compRatio X) (1 / 2 + t * I)‖ ≤ (X : ℝ) ^ (a / 2) / (Ξ / Real.log X) := hd
    _ = 1 / Ξ * ((X : ℝ) ^ (a / 2) * Real.log X) := by field_simp

/-- The bounded compensated target gives the slack target (any fixed bound is eventually `≤ X^a`). -/
theorem slackTarget_of_compTarget (h : CompTarget) : SlackTarget := by
  obtain ⟨M, Ξ, hΞ, hb⟩ := h
  refine ⟨1, fun a ha => ⟨Ξ, hΞ, ?_⟩⟩
  have hM : ∀ᶠ X : ℕ in atTop, M ≤ (X : ℝ) ^ a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  filter_upwards [hb 1 1 le_rfl, hM] with X hX hXM s hs
  exact (hX 1 ⟨le_rfl, le_rfl⟩ s (by exact_mod_cast hs)).trans hXM

/-- The full chain, through the slack. -/
theorem riemannHypothesis_of_slackTarget (h : SlackTarget) : RiemannHypothesis :=
  riemannHypothesis_of_speedTarget (speedTarget_of_slackTarget h)

end Generations
