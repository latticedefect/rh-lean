import Mathlib

/-!
# The pole-compensated ratio, and the bridge to the Riemann hypothesis

**The defect in the uncompensated target.** In a fixed window, as `X → ∞`, the sieve's phase speed
carries ζ's pole term `Re[X^{1/2-it}/(1/2-it)]`, of size `√X/|t|` (V49: speed 382 at `t = 20`,
`X = 10⁸`, pole prediction 383). So `RobustTarget` is false, and `not_robustTarget` proves it from
Mathlib's ζ alone (V49 also measures 14 births in `[20, 21]` at `X = 10⁷`: `LateRatchet` fails too).

**The repair.** Compensate each prime by its density: divide `E_X(s)` by
`exp(Σ_{2 ≤ n ≤ X} n^{-s} / log n)` (Cramér). The compensated ratio
`compRatio X s = R_X(s) · exp(C_X(s) - C_X(1-s))`
* is analytic and zero-free in the strip, unimodular on the line, and on the line equals
  `exp(-2i Φ̃_X(t))` with `Φ̃_X = Φ_X - Im C_X(1/2+it)` (`compRatio_on_line`);
* has log-derivative on the line equal to `2 Σ_{n ≤ X} (Λ(n) - 1) n^{-1/2} cos(t log n)` up to a
  constant and `O(log² X)` (`psum_comp_identity`, `norm_vonMangoldt_sub_euler_le`).

**The bridge.** `CompTarget` (compensated ratio bounded within `Ξ / log X` of the line, late depths)
gives, by Cauchy, speed `O(log X)`, hence the twisted sums are `O(log² x)`, hence (Mellin
continuation, `MellinRH.lean`) **`riemannHypothesis_of_compTarget : CompTarget → RiemannHypothesis`**.
Boundedness is more than the bridge uses: `Slack.lean` weakens the target to RH strength
(`SlackTarget`, `SpeedTarget`).
-/

open Complex Filter Topology Asymptotics Set ComplexConjugate

namespace Generations

/-! ### Derivatives of `n^{-s}` -/

lemma natCast_cpow_hasDerivAt {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    HasDerivAt (fun s : ℂ => (n : ℂ) ^ (-s)) (-((n : ℂ) ^ (-s) * (Real.log n : ℂ))) s := by
  have h := (hasDerivAt_neg s).const_cpow (c := (n : ℂ)) (Or.inl (Nat.cast_ne_zero.mpr hn))
  convert h using 1
  rw [Complex.natCast_log]
  ring

lemma natCast_pow_cpow (p k : ℕ) (s : ℂ) : (((p ^ k : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-! ### The Cramér compensation -/

/-- **Cramér compensation**: the integers `2 ≤ n ≤ X`, each with the prime density `1/log n`. -/
noncomputable def cramerSum (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 X, (n : ℂ) ^ (-s) / (Real.log n : ℂ)

theorem hasDerivAt_cramerSum (X : ℕ) (s : ℂ) :
    HasDerivAt (cramerSum X) (-∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-s)) s := by
  have h : ∀ k ∈ Finset.Icc 2 X, HasDerivAt (fun s : ℂ => (k : ℂ) ^ (-s) / (Real.log k : ℂ))
      (-(k : ℂ) ^ (-s)) s := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    have hlog : (Real.log k : ℂ) ≠ 0 := by
      have : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      exact_mod_cast this.ne'
    have := (natCast_cpow_hasDerivAt hk0 s).div_const (Real.log k : ℂ)
    convert this using 1
    field_simp
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum h

lemma differentiable_cramerSum (X : ℕ) : Differentiable ℂ (cramerSum X) := fun s =>
  (hasDerivAt_cramerSum X s).differentiableAt

lemma natCast_cpow_conj (n : ℕ) (s : ℂ) : (n : ℂ) ^ (-conj s) = conj ((n : ℂ) ^ (-s)) := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [show -conj s = conj (-s) by simp, Complex.cpow_conj _ _ harg]
  simp

theorem cramerSum_conj (X : ℕ) (s : ℂ) : cramerSum X (conj s) = conj (cramerSum X s) := by
  unfold cramerSum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [map_div₀, natCast_cpow_conj, Complex.conj_ofReal]

/-! ### The compensated ratio -/

/-- **The pole-compensated self-interference ratio** `R_X(s) · exp(C_X(s) - C_X(1-s))`. -/
noncomputable def compRatio (X : ℕ) (s : ℂ) : ℂ :=
  selfRatio X s * Complex.exp (cramerSum X s - cramerSum X (1 - s))

/-- The compensated sieve phase: `Φ̃_X(t) = Φ_X(t) - Im C_X(1/2 + it)`. -/
noncomputable def compPhase (X : ℕ) (t : ℝ) : ℝ :=
  zetaSievePhase X t - (cramerSum X (1 / 2 + t * I)).im

lemma differentiable_cramer_diff (X : ℕ) :
    Differentiable ℂ (fun s => cramerSum X s - cramerSum X (1 - s)) :=
  (differentiable_cramerSum X).sub ((differentiable_cramerSum X).comp
    (differentiable_const _ |>.sub differentiable_id))

theorem differentiableOn_compRatio (X : ℕ) :
    DifferentiableOn ℂ (compRatio X) {s : ℂ | 0 < s.re ∧ s.re < 1} :=
  (differentiableOn_selfRatio X).mul
    ((differentiable_cramer_diff X).cexp.differentiableOn)

theorem compRatio_ne_zero (X : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    compRatio X s ≠ 0 :=
  mul_ne_zero (selfRatio_ne_zero X h0 h1) (Complex.exp_ne_zero _)

/-- **On the line the compensated ratio is the compensated phase.** -/
theorem compRatio_on_line (X : ℕ) (t : ℝ) :
    compRatio X (1 / 2 + t * I) = Complex.exp (-(2 * (compPhase X t : ℂ)) * I) := by
  unfold compRatio compPhase
  rw [selfRatio_on_line, one_sub_line, cramerSum_conj, Complex.sub_conj, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_exp_real_mul_I (x : ℝ) : ‖Complex.exp (-(2 * (x : ℂ)) * I)‖ = 1 := by
  rw [show -(2 * (x : ℂ)) * I = ((-(2 * x) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_selfRatio_on_line (X : ℕ) (t : ℝ) : ‖selfRatio X (1 / 2 + t * I)‖ = 1 := by
  rw [selfRatio_on_line]; exact norm_exp_real_mul_I _

theorem norm_compRatio_on_line (X : ℕ) (t : ℝ) : ‖compRatio X (1 / 2 + t * I)‖ = 1 := by
  rw [compRatio_on_line]; exact norm_exp_real_mul_I _

/-! ### The compensated robust target -/

/-- On every window, for all late depths, the compensated ratio stays bounded by `M` within
`Ξ / log X` of the critical line. -/
def CompRatioBounded (M Ξ : ℝ) : Prop :=
  ∀ a b : ℝ, 1 ≤ a → ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc a b, ∀ s : ℂ,
    ‖s - (1 / 2 + t * I)‖ ≤ Ξ / Real.log X → ‖compRatio X s‖ ≤ M

/-- **The compensated robust target.** -/
def CompTarget : Prop := ∃ M Ξ : ℝ, 0 < Ξ ∧ CompRatioBounded M Ξ

/-! ### Cauchy estimate at the line -/

theorem norm_deriv_le_near_line {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s : ℂ | 0 < s.re ∧ s.re < 1}) {t ρ M : ℝ} (hρ : 0 < ρ)
    (hρ2 : ρ < 1 / 2) (hb : ∀ s : ℂ, ‖s - (1 / 2 + t * I)‖ ≤ ρ → ‖f s‖ ≤ M) :
    ‖deriv f (1 / 2 + t * I)‖ ≤ M / ρ := by
  set c : ℂ := 1 / 2 + t * I with hc
  have hball : Metric.closedBall c ρ ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1} := by
    intro s hs
    have hd : |s.re - c.re| ≤ ρ := by
      calc |s.re - c.re| = |(s - c).re| := by simp
        _ ≤ ‖s - c‖ := Complex.abs_re_le_norm _
        _ ≤ ρ := by simpa [dist_eq_norm] using hs
    have hcr : c.re = 1 / 2 := by simp [hc]
    rw [hcr] at hd
    exact ⟨by linarith [abs_le.mp hd], by linarith [abs_le.mp hd]⟩
  have hcl : DiffContOnCl ℂ f (Metric.ball c ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hρ.ne']; exact hf.mono hball
  have hbound : ∀ z ∈ Metric.sphere c ρ, ‖f z‖ ≤ M := by
    intro z hz
    exact hb z (by rw [mem_sphere_iff_norm] at hz; rw [hz])
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hcl hbound

/-- A unimodular-on-the-line family bounded near the line has log-derivative `O(log X)` there. -/
theorem eventually_norm_logDeriv_le {F : ℕ → ℂ → ℂ}
    (hF : ∀ X, DifferentiableOn ℂ (F X) {s : ℂ | 0 < s.re ∧ s.re < 1}) {t M Ξ : ℝ}
    (hunit : ∀ X, ‖F X (1 / 2 + t * I)‖ = 1) (hΞ : 0 < Ξ)
    (hb : ∀ᶠ X : ℕ in atTop, ∀ s : ℂ, ‖s - (1 / 2 + t * I)‖ ≤ Ξ / Real.log X → ‖F X s‖ ≤ M) :
    ∀ᶠ X : ℕ in atTop, ‖logDeriv (F X) (1 / 2 + t * I)‖ ≤ M * Real.log X / Ξ := by
  have hlog : ∀ᶠ X : ℕ in atTop, 2 * Ξ < Real.log X :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 * Ξ)
  filter_upwards [hb, hlog] with X hX hL
  have hLpos : 0 < Real.log X := by linarith
  have hρ : 0 < Ξ / Real.log X := div_pos hΞ hLpos
  have hρ2 : Ξ / Real.log X < 1 / 2 := by rw [div_lt_iff₀ hLpos]; linarith
  have hd := norm_deriv_le_near_line (hF X) hρ hρ2 hX
  rw [logDeriv_apply, norm_div, hunit X, div_one]
  calc ‖deriv (F X) (1 / 2 + t * I)‖ ≤ M / (Ξ / Real.log X) := hd
    _ = M * Real.log X / Ξ := by field_simp

/-! ### Log-derivatives -/

/-- The primes up to `X` (the index set of the Euler half). -/
abbrev primesTo (X : ℕ) : Finset ℕ := (Finset.range (X + 1)).filter Nat.Prime

/-- One Euler factor's contribution to `-E_X'/E_X`: `log p · p^{-s} / (1 - p^{-s})`. -/
noncomputable def eulerTerm (p : ℕ) (s : ℂ) : ℂ :=
  (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))

lemma hasDerivAt_euler_factor {p : ℕ} (hp : p.Prime) (s : ℂ) :
    HasDerivAt (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) ((p : ℂ) ^ (-s) * (Real.log p : ℂ)) s := by
  have := (natCast_cpow_hasDerivAt hp.ne_zero s).const_sub 1
  simpa using this

lemma logDeriv_euler_factor {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s : ℂ => (1 - (p : ℂ) ^ (-s))⁻¹) s = -eulerTerm p s := by
  have h1 := euler_factor_ne_zero' hp hs
  have hinv : HasDerivAt (fun s : ℂ => (1 - (p : ℂ) ^ (-s))⁻¹)
      (-((p : ℂ) ^ (-s) * (Real.log p : ℂ)) / (1 - (p : ℂ) ^ (-s)) ^ 2) s :=
    (hasDerivAt_euler_factor hp s).inv h1
  rw [logDeriv_apply, hinv.deriv, eulerTerm]
  field_simp

theorem logDeriv_eulerHalf (X : ℕ) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (eulerHalf X) s = -∑ p ∈ primesTo X, eulerTerm p s := by
  have h := logDeriv_prod (s := primesTo X) (f := fun (p : ℕ) (s : ℂ) => (1 - (p : ℂ) ^ (-s))⁻¹)
    (x := s) (fun p hp => inv_ne_zero (euler_factor_ne_zero' (Finset.mem_filter.mp hp).2 hs))
    (fun p hp => ((hasDerivAt_euler_factor (Finset.mem_filter.mp hp).2 s).differentiableAt).inv
      (euler_factor_ne_zero' (Finset.mem_filter.mp hp).2 hs))
  have e : logDeriv (eulerHalf X) s =
      ∑ p ∈ primesTo X, logDeriv (fun s : ℂ => (1 - (p : ℂ) ^ (-s))⁻¹) s := h
  rw [e, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun p hp => logDeriv_euler_factor (Finset.mem_filter.mp hp).2 hs)

theorem logDeriv_eulerHalf_reflect (X : ℕ) {s : ℂ} (hs : s.re < 1) :
    logDeriv (fun s => eulerHalf X (1 - s)) s = ∑ p ∈ primesTo X, eulerTerm p (1 - s) := by
  have h := logDeriv_comp (f := eulerHalf X) (g := fun s : ℂ => 1 - s) (x := s)
    (differentiableAt_eulerHalf X (re_one_sub_pos hs)) (differentiableAt_id.const_sub 1)
  have e : logDeriv (fun s => eulerHalf X (1 - s)) s =
      logDeriv (eulerHalf X) (1 - s) * deriv (fun s : ℂ => 1 - s) s := h
  have hd1 : deriv (fun s : ℂ => 1 - s) s = -1 := by
    simpa using ((hasDerivAt_id s).const_sub (1 : ℂ)).deriv
  rw [e, logDeriv_eulerHalf X (re_one_sub_pos hs), hd1]
  ring

lemma chiZ_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : chiZ s ≠ 0 :=
  mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (re_one_sub_pos h1))
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h0))

lemma differentiableAt_chiZ {s : ℂ} (h1 : s.re < 1) : DifferentiableAt ℂ chiZ s :=
  ((differentiableAt_Gammaℝ (re_one_sub_pos h1)).comp s (differentiableAt_id.const_sub 1)).mul
    (Complex.differentiable_Gammaℝ_inv s)

/-- **The log-derivative of the self-interference ratio**: the lens, plus each prime twice. -/
theorem logDeriv_selfRatio (X : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    logDeriv (selfRatio X) s = logDeriv chiZ s + ∑ p ∈ primesTo X, eulerTerm p (1 - s) +
      ∑ p ∈ primesTo X, eulerTerm p s := by
  have hE1 : eulerHalf X (1 - s) ≠ 0 := eulerHalf_ne_zero X (re_one_sub_pos h1)
  have hE0 : eulerHalf X s ≠ 0 := eulerHalf_ne_zero X h0
  have hdE1 : DifferentiableAt ℂ (fun z => eulerHalf X (1 - z)) s :=
    (differentiableAt_eulerHalf X (re_one_sub_pos h1)).comp s (differentiableAt_id.const_sub 1)
  have step1 : logDeriv (selfRatio X) s =
      logDeriv (fun z => chiZ z * eulerHalf X (1 - z)) s - logDeriv (eulerHalf X) s :=
    logDeriv_div (f := fun z => chiZ z * eulerHalf X (1 - z)) (g := eulerHalf X) s
      (mul_ne_zero (chiZ_ne_zero h0 h1) hE1) hE0 ((differentiableAt_chiZ h1).mul hdE1)
      (differentiableAt_eulerHalf X h0)
  have step2 : logDeriv (fun z => chiZ z * eulerHalf X (1 - z)) s =
      logDeriv chiZ s + logDeriv (fun z => eulerHalf X (1 - z)) s :=
    logDeriv_mul (f := chiZ) (g := fun z => eulerHalf X (1 - z)) s (chiZ_ne_zero h0 h1) hE1
      (differentiableAt_chiZ h1) hdE1
  rw [step1, step2, logDeriv_eulerHalf X h0, logDeriv_eulerHalf_reflect X h1]
  ring

/-- **The log-derivative of the compensated ratio**: the primes minus the integers, twice. -/
theorem logDeriv_compRatio (X : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    logDeriv (compRatio X) s = logDeriv chiZ s + ∑ p ∈ primesTo X, eulerTerm p (1 - s) +
      ∑ p ∈ primesTo X, eulerTerm p s - ∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-s) -
      ∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-(1 - s)) := by
  set h : ℂ → ℂ := fun s => cramerSum X s - cramerSum X (1 - s) with hh
  have hd : HasDerivAt h (-∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-s) -
      (-∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-(1 - s))) * (-1)) s := by
    have h2 := (hasDerivAt_cramerSum X (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)
    exact (hasDerivAt_cramerSum X s).sub (by simpa using h2)
  have hexp : logDeriv (fun z => Complex.exp (h z)) s =
      -∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-s) - ∑ k ∈ Finset.Icc 2 X, (k : ℂ) ^ (-(1 - s)) := by
    rw [logDeriv_apply, hd.cexp.deriv]
    field_simp
  have hsr : DifferentiableAt ℂ (selfRatio X) s :=
    ((differentiableOn_selfRatio X) s ⟨h0, h1⟩).differentiableAt
      ((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const) |>.mem_nhds ⟨h0, h1⟩)
  have step : logDeriv (compRatio X) s =
      logDeriv (selfRatio X) s + logDeriv (fun z => Complex.exp (h z)) s :=
    logDeriv_mul (f := selfRatio X) (g := fun z => Complex.exp (h z)) s
      (selfRatio_ne_zero X h0 h1) (Complex.exp_ne_zero _) hsr hd.differentiableAt.cexp
  rw [step, hexp, logDeriv_selfRatio X h0 h1]
  ring

/-! ### Prime-power bookkeeping -/

/-- `Σ_{n ≤ X} Λ(n) f(n)` as a sum over prime powers `p^{k+1} ≤ X`. -/
theorem sum_vonMangoldt_eq (X : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, vonM n * f n =
      ∑ p ∈ primesTo X, ∑ k ∈ Finset.range (Nat.log p X), (Real.log p : ℂ) * f (p ^ (k + 1)) := by
  have hfilt : ∑ n ∈ Finset.Icc 1 X, vonM n * f n =
      ∑ n ∈ (Finset.Icc 1 X).filter IsPrimePow, vonM n * f n := by
    refine (Finset.sum_filter_of_ne (fun n _ hn => ?_)).symm
    by_contra h
    apply hn
    simp [vonM, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  rw [hfilt, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 ^ (x.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hpX, hp⟩, hk⟩ := hx
    have hX0 : X ≠ 0 := by have := hp.two_le; omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_pow _ _ hp.pos, ?_⟩, (isPrimePow_nat_iff _).mpr ⟨p, k + 1, hp, by omega, rfl⟩⟩
    exact (Nat.pow_le_pow_right hp.pos hk).trans (Nat.pow_log_le_self p hX0)
  · rintro ⟨p, k⟩ hx ⟨q, l⟩ hy hxy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx hy
    obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hx.1.2 hy.1.2 hxy
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnX⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨⟨p, j⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨?_, hp⟩, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.le_self_pow (by omega : j + 1 ≠ 0) p).trans hnX)
    · have := Nat.le_log_of_pow_le hp.one_lt hnX; omega
  · rintro ⟨p, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    simp only [vonM, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime hx.1.2]

/-- Euler term minus its truncation: the geometric tail. -/
lemma eulerTerm_sub_partial {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) (K : ℕ) :
    eulerTerm p s - ∑ k ∈ Finset.range K, (Real.log p : ℂ) * (((p ^ (k + 1) : ℕ) : ℂ)) ^ (-s) =
      (Real.log p : ℂ) * ((p : ℂ) ^ (-s)) ^ (K + 1) / (1 - (p : ℂ) ^ (-s)) := by
  have hz1 : 1 - (p : ℂ) ^ (-s) ≠ 0 := euler_factor_ne_zero' hp hs
  simp_rw [natCast_pow_cpow]
  set z := (p : ℂ) ^ (-s) with hz
  have hz1' : z - 1 ≠ 0 := fun h => hz1 (by linear_combination -h)
  have hzne : z ≠ 1 := fun h => hz1' (by rw [h]; ring)
  rw [← Finset.mul_sum, eulerTerm, ← hz]
  have hgeom : ∑ k ∈ Finset.range K, z ^ (k + 1) = z * ((z ^ K - 1) / (z - 1)) := by
    rw [← geom_sum_eq hzne, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hgeom]
  field_simp
  ring

lemma norm_eulerTail_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : s.re = 1 / 2) {K : ℕ} (hK : 1 ≤ K) :
    ‖(Real.log p : ℂ) * ((p : ℂ) ^ (-s)) ^ (K + 1) / (1 - (p : ℂ) ^ (-s))‖ ≤
      4 * (Real.log p / p) := by
  set z := (p : ℂ) ^ (-s) with hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hzn : ‖z‖ = (√(p : ℝ))⁻¹ := by
    rw [hz, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, hs,
      Real.rpow_neg hp0.le, Real.sqrt_eq_rpow]
  have hsq : ‖z‖ ^ 2 = 1 / p := by
    rw [hzn, inv_pow, Real.sq_sqrt hp0.le, one_div]
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hz34 : ‖z‖ ≤ 3 / 4 := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    nlinarith
  have hden : 1 / 4 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith
  have hpow : ‖z‖ ^ (K + 1) ≤ ‖z‖ ^ 2 :=
    pow_le_pow_of_le_one hz0 (by linarith) (by omega)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  rw [div_le_iff₀ (by linarith)]
  calc Real.log p * ‖z‖ ^ (K + 1) ≤ Real.log p * (1 / p) := by
        rw [← hsq]; exact mul_le_mul_of_nonneg_left hpow hlog
    _ = 4 * (Real.log p / p) * (1 / 4) := by ring
    _ ≤ 4 * (Real.log p / p) * ‖1 - z‖ := by
        apply mul_le_mul_of_nonneg_left hden
        have : 0 ≤ Real.log p / p := div_nonneg hlog hp0.le
        linarith

lemma sum_inv_le_one_add_log (X : ℕ) : ∑ n ∈ Finset.Icc 1 X, (1 / (n : ℝ)) ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma sum_log_div_le (X : ℕ) :
    ∑ p ∈ primesTo X, Real.log p / p ≤ Real.log X * (1 + Real.log X) := by
  have hsub : primesTo X ⊆ Finset.Icc 1 X := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_Icc]; exact ⟨hp.2.one_lt.le, by omega⟩
  calc ∑ p ∈ primesTo X, Real.log p / p ≤ ∑ n ∈ Finset.Icc 1 X, Real.log n / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ =>
          div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n))
    _ ≤ ∑ n ∈ Finset.Icc 1 X, Real.log X * (1 / (n : ℝ)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn' := Finset.mem_Icc.mp hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log hn0 (by exact_mod_cast hn'.2)) hn0.le
    _ = Real.log X * ∑ n ∈ Finset.Icc 1 X, (1 / (n : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ Real.log X * (1 + Real.log X) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log X) (Real.log_natCast_nonneg X)

/-- The truncated von Mangoldt sum minus the Euler sum at the line: `T_X(s)`. -/
noncomputable def eulerGap (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, vonM n * (n : ℂ) ^ (-s) - ∑ p ∈ primesTo X, eulerTerm p s

/-- **The Euler half and the truncated `Λ`-sum differ by `O(log² X)` on the line.** -/
theorem norm_eulerGap_le (X : ℕ) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖eulerGap X s‖ ≤ 4 * (Real.log X * (1 + Real.log X)) := by
  have hs0 : 0 < s.re := by rw [hs]; norm_num
  unfold eulerGap
  rw [sum_vonMangoldt_eq X (fun n => (n : ℂ) ^ (-s)), ← Finset.sum_sub_distrib]
  calc ‖∑ p ∈ primesTo X, (∑ k ∈ Finset.range (Nat.log p X),
          (Real.log p : ℂ) * (((p ^ (k + 1) : ℕ) : ℂ)) ^ (-s) - eulerTerm p s)‖
      ≤ ∑ p ∈ primesTo X, ‖∑ k ∈ Finset.range (Nat.log p X),
          (Real.log p : ℂ) * (((p ^ (k + 1) : ℕ) : ℂ)) ^ (-s) - eulerTerm p s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ primesTo X, 4 * (Real.log p / p) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpp := (Finset.mem_filter.mp hp).2
        have hpX : p ≤ X := by have := (Finset.mem_filter.mp hp).1; simp at this; omega
        have hK : 1 ≤ Nat.log p X := Nat.log_pos hpp.one_lt hpX
        rw [norm_sub_rev, eulerTerm_sub_partial hpp hs0]
        exact norm_eulerTail_le hpp hs hK
    _ = 4 * ∑ p ∈ primesTo X, Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ 4 * (Real.log X * (1 + Real.log X)) := by
        have := sum_log_div_le X; linarith

/-! ### The sieve's log-derivative is the twisted prime sum -/

lemma one_sub_half_add (t : ℝ) : (1 : ℂ) - (1 / 2 + t * I) = 1 / 2 - t * I := by ring

lemma sum_Icc_one_eq {X : ℕ} (hX : 1 ≤ X) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 X, f n = f 1 + ∑ n ∈ Finset.Icc 2 X, f n := by
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩)]
  congr 2
  ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega

lemma half_add_re (t : ℝ) : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp
lemma half_sub_re (t : ℝ) : (1 / 2 - t * I : ℂ).re = 1 / 2 := by simp

/-- **Compensated identity.** At depth `X`, the twisted sum `Σ_{n ≤ X} (Λ(n) - 1)·2Re n^{-s₀}` equals
the log-derivative of the compensated ratio at `s₀ = 1/2 + it`, minus the lens, plus the two
Euler gaps, minus `2`. -/
theorem psum_comp_identity {X : ℕ} (hX : 1 ≤ X) (t : ℝ) :
    psum (symTwist (vonM - 1) t) X =
      logDeriv (compRatio X) (1 / 2 + t * I) - logDeriv chiZ (1 / 2 + t * I) +
        eulerGap X (1 / 2 + t * I) + eulerGap X (1 / 2 - t * I) - 2 := by
  have h0 : 0 < (1 / 2 + t * I : ℂ).re := by rw [half_add_re]; norm_num
  have h1 : (1 / 2 + t * I : ℂ).re < 1 := by rw [half_add_re]; norm_num
  rw [psum_natCast, logDeriv_compRatio X h0 h1, one_sub_half_add]
  unfold symTwist twist eulerGap
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, sub_mul, one_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sum_Icc_one_eq hX (fun n => (n : ℂ) ^ (-(1 / 2 + t * I))),
    sum_Icc_one_eq hX (fun n => (n : ℂ) ^ (-(1 / 2 - t * I)))]
  simp only [Nat.cast_one, one_cpow]
  ring

/-- **Uncompensated identity.** -/
theorem psum_self_identity (X : ℕ) (t : ℝ) :
    psum (symTwist vonM t) X =
      logDeriv (selfRatio X) (1 / 2 + t * I) - logDeriv chiZ (1 / 2 + t * I) +
        eulerGap X (1 / 2 + t * I) + eulerGap X (1 / 2 - t * I) := by
  have h0 : 0 < (1 / 2 + t * I : ℂ).re := by rw [half_add_re]; norm_num
  have h1 : (1 / 2 + t * I : ℂ).re < 1 := by rw [half_add_re]; norm_num
  rw [psum_natCast, logDeriv_selfRatio X h0 h1, one_sub_half_add]
  unfold symTwist twist eulerGap
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  ring

/-! ### From `O(log² X)` on the integers to `O(x^ε)` -/

theorem psum_isBigO_rpow_of_log_sq (g : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ X : ℕ in atTop, ‖psum g X‖ ≤ C * (1 + Real.log X) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    psum g =O[atTop] fun x => x ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 : psum g =O[atTop] fun x : ℝ => (1 + Real.log x) ^ 2 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with x hx
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hfl : N ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hps : psum g x = psum g (⌊x⌋₊ : ℝ) := by simp [psum]
    have hfl0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hfl1
    have hlog : Real.log ⌊x⌋₊ ≤ Real.log x :=
      Real.log_le_log hfl0 (Nat.floor_le (by linarith))
    have hlog0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_natCast_nonneg _
    rw [hps, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖psum g ⌊x⌋₊‖ ≤ C * (1 + Real.log ⌊x⌋₊) ^ 2 := hN _ hfl
      _ ≤ C * (1 + Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC
  have h2 : (fun x : ℝ => (1 + Real.log x) ^ 2) =O[atTop] fun x => x ^ ε := by
    have hlo := (isLittleO_log_rpow_rpow_atTop 2 hε).isBigO
    refine (IsBigO.of_bound 4 ?_).trans hlo
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hL : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
    rw [Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    nlinarith
  exact h1.trans h2

/-! ### The bridge -/

lemma norm_combo_le (a b c d e : ℂ) :
    ‖a - b + c + d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a - b + c + d) e
  have h2 := norm_add_le (a - b + c) d
  have h3 := norm_add_le (a - b) c
  have h4 := norm_sub_le a b
  linarith

lemma norm_combo4_le (a b c d : ℂ) : ‖a - b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h2 := norm_add_le (a - b + c) d
  have h3 := norm_add_le (a - b) c
  have h4 := norm_sub_le a b
  linarith

lemma log_sq_bounds (L : ℝ) (hL : 0 ≤ L) : L ≤ (1 + L) ^ 2 ∧ 1 ≤ (1 + L) ^ 2 ∧
    L * (1 + L) ≤ (1 + L) ^ 2 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Compensated target ⇒ twisted compensated sums are `O(log² X)`** (height `t = 1`). -/
theorem eventually_psum_comp_le {M Ξ : ℝ} (hΞ : 0 < Ξ) (hb : CompRatioBounded M Ξ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      ‖psum (symTwist (vonM - 1) 1) X‖ ≤ C * (1 + Real.log X) ^ 2 := by
  have hb' : ∀ᶠ X : ℕ in atTop, ∀ s : ℂ, ‖s - (1 / 2 + ((1 : ℝ) : ℂ) * I)‖ ≤ Ξ / Real.log X →
      ‖compRatio X s‖ ≤ M := by
    filter_upwards [hb 1 1 le_rfl] with X hX s hs using hX 1 ⟨le_rfl, le_rfl⟩ s hs
  have hspeed := eventually_norm_logDeriv_le (F := compRatio) differentiableOn_compRatio
    (fun X => norm_compRatio_on_line X 1) hΞ hb'
  set c₀ := logDeriv chiZ (1 / 2 + ((1 : ℝ) : ℂ) * I)
  refine ⟨|M| / Ξ + ‖c₀‖ + 10, by positivity, ?_⟩
  filter_upwards [hspeed, eventually_ge_atTop 1] with X hX hX1
  set L := Real.log X with hLdef
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg X
  obtain ⟨hA, hB, hC⟩ := log_sq_bounds L hL0
  have hg1 := norm_eulerGap_le X (half_add_re 1)
  have hg2 := norm_eulerGap_le X (half_sub_re 1)
  rw [← hLdef] at hg1 hg2
  rw [psum_comp_identity hX1 1]
  refine (norm_combo_le _ _ _ _ _).trans ?_
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hM : M * L / Ξ ≤ |M| / Ξ * (1 + L) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hΞ]
    exact mul_le_mul (le_abs_self M) hA hL0 (abs_nonneg M)
  have hc : ‖c₀‖ ≤ ‖c₀‖ * (1 + L) ^ 2 := le_mul_of_one_le_right (norm_nonneg _) hB
  nlinarith

/-- **Uncompensated target ⇒ twisted uncompensated sums are `O(log² X)`** (height `t = 1`). -/
theorem eventually_psum_self_le {M Ξ : ℝ} (hΞ : 0 < Ξ) (hb : RatioBounded M Ξ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      ‖psum (symTwist vonM 1) X‖ ≤ C * (1 + Real.log X) ^ 2 := by
  have hb' : ∀ᶠ X : ℕ in atTop, ∀ s : ℂ, ‖s - (1 / 2 + ((1 : ℝ) : ℂ) * I)‖ ≤ Ξ / Real.log X →
      ‖selfRatio X s‖ ≤ M := by
    filter_upwards [hb 1 1 le_rfl] with X hX s hs using hX 1 ⟨le_rfl, le_rfl⟩ s hs
  have hspeed := eventually_norm_logDeriv_le (F := selfRatio) differentiableOn_selfRatio
    (fun X => norm_selfRatio_on_line X 1) hΞ hb'
  set c₀ := logDeriv chiZ (1 / 2 + ((1 : ℝ) : ℂ) * I)
  refine ⟨|M| / Ξ + ‖c₀‖ + 10, by positivity, ?_⟩
  filter_upwards [hspeed] with X hX
  set L := Real.log X with hLdef
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg X
  obtain ⟨hA, hB, hC⟩ := log_sq_bounds L hL0
  have hg1 := norm_eulerGap_le X (half_add_re 1)
  have hg2 := norm_eulerGap_le X (half_sub_re 1)
  rw [← hLdef] at hg1 hg2
  rw [psum_self_identity X 1]
  refine (norm_combo4_le _ _ _ _).trans ?_
  have hM : M * L / Ξ ≤ |M| / Ξ * (1 + L) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hΞ]
    exact mul_le_mul (le_abs_self M) hA hL0 (abs_nonneg M)
  have hc : ‖c₀‖ ≤ ‖c₀‖ * (1 + L) ^ 2 := le_mul_of_one_le_right (norm_nonneg _) hB
  nlinarith

/-- **THE BRIDGE: the compensated robust target implies the Riemann hypothesis** (Mathlib's
`RiemannHypothesis`). -/
theorem riemannHypothesis_of_compTarget (h : CompTarget) : RiemannHypothesis := by
  obtain ⟨M, Ξ, hΞ, hb⟩ := h
  obtain ⟨C, hC, hev⟩ := eventually_psum_comp_le hΞ hb
  exact riemannHypothesis_of_twisted_bound 1
    (fun ε hε => psum_isBigO_rpow_of_log_sq _ hC hev hε)

/-- **The uncompensated robust target is false** (ζ's pole), unconditionally. -/
theorem not_robustTarget : ¬ RobustTarget := by
  rintro ⟨M, Ξ, hΞ, hb⟩
  obtain ⟨C, hC, hev⟩ := eventually_psum_self_le hΞ hb
  exact false_of_twisted_bound_vonMangoldt (t := 1) one_ne_zero (ε := 1 / 4) (by norm_num)
    (by norm_num) (psum_isBigO_rpow_of_log_sq _ hC hev (by norm_num))

end Generations
