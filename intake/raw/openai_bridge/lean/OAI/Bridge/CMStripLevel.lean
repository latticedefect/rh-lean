import OAI.Bridge.Hurwitz
import OAI.Bridge.CMWindow

/-!
# The strip levels: theta functions, the completed function, the continued evolution (2026-10-20)

Definitions and level-wise facts for `CMStrip`. The convergence statement itself is in `CMStrip.lean`.

At level `p`, the level's complex-time evolution is `𝒮(s) = Σ_f w_f L(f, s)`, a positive combination of
weight-2 L-functions of level `p`. Its completed function, by the split Mellin integral (the
approximate functional equation), is
`Λ(s) = ∫_1^∞ θ_S(t) t^{s−1} dt − ∫_1^∞ θ_D(t) t^{1−s} dt`, where `θ_a(t) = Σ_n a(n) e^{−2πnt/√p}`. This
uses the level's Fricke identity `θ_S(1/y) = −y² θ_D(y)`. The dual coefficients are
`D(n) = ⟨P_η, B(n) W P_η⟩`, and `W` (Atkin–Lehner, Frobenius on supersingular `j`) sends `P_η` to `P_η̄`.

**Why the strip converges.**
* **The dual sum vanishes on the window.** There `D(n) = Σ_c η̄(c) R_c(n) · Σ_x η̄(x)²`, and for `η` of
  order ≥ 3, `η̄² ≠ 1`, so `Σ_x η̄(x)² = 0`.
* **Beyond the window, the dual sum is negligible.** Its terms are suppressed by `e^{−2πn/√p}` with
  `n ≥ N ≈ p/|D|`.
* **The main sum is a smoothed partial sum of `6·L(η, s)`.** Its cutoff is `√p`, which lies inside the
  window `N ≈ p/|D|`.

So `F(s) = Λ(s)/((√p/2π)^s Γ(s))/c → L(η, s)` locally uniformly on `Re s > 0` as `p → ∞`
(`strip_tendsto`). With the local Hurwitz theorem: if each compact part of `Re s > ½` is eventually
zero-free for the levels, then `L(η, s) ≠ 0` on `Re s > ½` (`LFunction_ne_zero_of_strip_levels`).

**Scope.** This requires `η` of order ≥ 3, for example the cubic ring class characters of conductor 6
and 9. For the trivial character (`L(η₀, s) = ζ(s)·(…)`), `W` fixes `P`, so `D = S` on the window. The
dual term then carries `p^{1−σ}`, which blows up on `σ < 1`, so these levels do not reach `ζ` itself.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.CMStrip
open SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow Bridge.Hurwitz

/-- The theta function of coefficients `a` at level `q`: `θ_a(t) = Σ_n a(n) e^{−2πnt/√q}`. -/
def theta (a : ℕ → ℂ) (q t : ℝ) : ℂ := ∑' n : ℕ, a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ)

/-- The completed function by the split Mellin integral: `∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`. -/
def completed (S D : ℕ → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (∫ t in Set.Ioi (1 : ℝ), theta S q t * (t : ℂ) ^ (s - 1)) -
    ∫ t in Set.Ioi (1 : ℝ), theta D q t * (t : ℂ) ^ (1 - s)

/-! ### Auxiliary analysis of the theta functions and the split Mellin integral -/

namespace ThetaAux

open Set

/-- A coefficient sequence with the `n^{3/2}` bound vanishes at `0`. -/
lemma a_zero {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) : a 0 = 0 := by
  have h := hb 0
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num)] at h
  simpa using h

lemma norm_le_sq {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) (n : ℕ) :
    ‖a n‖ ≤ 6 * (n : ℝ) ^ 2 := by
  refine (hb n).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_natCast] at this
    linarith

lemma rate_pos {q : ℝ} (hq : 0 < q) : 0 < 2 * π / Real.sqrt q := by
  have := Real.sqrt_pos.mpr hq
  positivity

lemma exp_term (q t : ℝ) (n : ℕ) :
    Real.exp (-2 * π * n * t / Real.sqrt q) = Real.exp (-(2 * π / Real.sqrt q * t) * n) := by
  congr 1; ring

lemma summable_term {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) := by
  have hr : 0 < 2 * π / Real.sqrt q * t := mul_pos (rate_pos hq) ht
  refine Summable.of_norm_bounded ((Real.summable_pow_mul_exp_neg_nat_mul 2 hr).mul_left 6)
    (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
  have := norm_le_sq hb n
  calc ‖a n‖ * Real.exp (-(2 * π / Real.sqrt q * t) * n)
      ≤ 6 * (n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q * t) * n) := by gcongr
    _ = 6 * ((n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q * t) * n)) := by ring

/-- **Exponential decay of the theta function on `[1, ∞)`.** -/
lemma theta_bound {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : 1 ≤ t) :
    ‖theta a q t‖ ≤
      (6 * Real.exp (2 * π / Real.sqrt q) *
        ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q) * n)) *
        Real.exp (-(2 * π / Real.sqrt q) * t) := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-ρ * n) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hρ
  have hterm : ∀ n : ℕ, ‖a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ)‖ ≤
      (6 * Real.exp ρ * Real.exp (-ρ * t)) * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [a_zero hb]; simp only [zero_mul, norm_zero]; positivity
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
      have hexp : Real.exp (-(ρ * t) * n) ≤ Real.exp ρ * Real.exp (-ρ * t) * Real.exp (-ρ * n) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hρ.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht))]
      calc ‖a n‖ * Real.exp (-(ρ * t) * n)
          ≤ (6 * (n : ℝ) ^ 2) * (Real.exp ρ * Real.exp (-ρ * t) * Real.exp (-ρ * n)) :=
            mul_le_mul (norm_le_sq hb n) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have := tsum_of_norm_bounded ((hsum.mul_left (6 * Real.exp ρ * Real.exp (-ρ * t))).hasSum) hterm
  unfold theta
  calc _ ≤ _ := this
    _ = _ := by rw [tsum_mul_left]; ring

lemma theta_continuousOn {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) : ContinuousOn (theta a q) (Ici 1) := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hsum : Summable fun n : ℕ => 6 * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 2 hρ).mul_left 6
  unfold theta
  refine continuousOn_tsum (u := fun n : ℕ => 6 * ((n : ℝ) ^ 2 * Real.exp (-ρ * n)))
    (fun n => Continuous.continuousOn (by fun_prop)) hsum (fun n t ht => ?_)
  have ht1 : (1 : ℝ) ≤ t := ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_term]
  have hexp : Real.exp (-(ρ * t) * n) ≤ Real.exp (-ρ * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hρ.le (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ht1))]
  calc ‖a n‖ * Real.exp (-(ρ * t) * n)
      ≤ (6 * (n : ℝ) ^ 2) * Real.exp (-ρ * n) :=
        mul_le_mul (norm_le_sq hb n) hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

open Asymptotics in
/-- The Mellin transform of a function supported on `(1, ∞)` with exponential decay is entire. -/
lemma tail_mellin {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn f (Ici 1))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) :
    (∀ s : ℂ, MellinConvergent (indicator (Ioi 1) f) s) ∧
    (∀ s : ℂ, DifferentiableAt ℂ (mellin (indicator (Ioi 1) f)) s) := by
  have hint : IntegrableOn f (Ioi 1) := by
    refine Integrable.mono' (g := fun t => C * Real.exp (-ρ * t)) ?_ ?_ ?_
    · exact (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul C
    · exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => hf t (le_of_lt ht))
  have hloc : LocallyIntegrableOn (indicator (Ioi 1) f) (Ioi 0) := by
    have : Integrable (indicator (Ioi 1) f) := (integrable_indicator_iff measurableSet_Ioi).mpr hint
    exact this.locallyIntegrable.locallyIntegrableOn _
  have htop : (indicator (Ioi 1) f) =O[Filter.atTop] fun t => Real.exp (-ρ * t) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with t ht
    rw [indicator_of_mem (mem_Ioi.mpr ht), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f t‖ ≤ C * Real.exp (-ρ * t) := hf t ht.le
      _ ≤ |C| * Real.exp (-ρ * t) := by gcongr; exact le_abs_self C
  have hbot (b : ℝ) : (indicator (Ioi 1) f) =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ => t ^ (-b)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [indicator_of_notMem (by simpa using ht.2.le)]
    simp
  exact ⟨fun s => mellinConvergent_of_isBigO_rpow_exp hρ hloc htop (hbot (s.re - 1)) (by linarith),
    fun s => mellin_differentiableAt_of_isBigO_rpow_exp hρ hloc htop (hbot (s.re - 1))
      (by linarith)⟩

lemma mellin_indicator_Ioi_one (f : ℝ → ℂ) (s : ℂ) :
    mellin (indicator (Ioi 1) f) s = ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * f t := by
  unfold mellin
  have : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • indicator (Ioi 1) f t =
      indicator (Ioi 1) (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [indicator, ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi]
  have hset : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hset]

lemma integrableOn_tail {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn f (Ici 1))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) (s : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) (Ioi 1) := by
  have h := (tail_mellin hρ hc hf).1 s
  unfold MellinConvergent at h
  have h2 := h.mono_set (Ioi_subset_Ioi (zero_le_one' ℝ))
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [indicator, ht]

lemma completed_eq_mellin {S D : ℕ → ℂ} {q : ℝ} (s : ℂ) :
    completed S D q s =
      mellin (indicator (Ioi 1) (theta S q)) s - mellin (indicator (Ioi 1) (theta D q)) (2 - s) := by
  unfold completed
  rw [mellin_indicator_Ioi_one, mellin_indicator_Ioi_one]
  have h : (2 : ℂ) - s - 1 = 1 - s := by ring
  rw [h]
  simp_rw [mul_comm (theta _ _ _)]

/-- `completed` is entire. -/
lemma completed_differentiable {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    Differentiable ℂ (completed S D q) := by
  have h1 := (tail_mellin (rate_pos hq) (theta_continuousOn hS hq)
    (fun t ht => theta_bound hS hq ht)).2
  have h2 := (tail_mellin (rate_pos hq) (theta_continuousOn hD hq)
    (fun t ht => theta_bound hD hq ht)).2
  have : completed S D q = fun s => mellin (indicator (Ioi 1) (theta S q)) s -
      mellin (indicator (Ioi 1) (theta D q)) (2 - s) := funext fun s => completed_eq_mellin s
  rw [this]
  intro s
  exact (h1 s).sub ((h2 (2 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id))

/-- **The Mellin transform of the theta function is the Dirichlet series.** -/
lemma mellin_theta_eq {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {s : ℂ} (hs : 5 / 2 < s.re) :
    mellin (theta a q) s =
      Complex.Gamma s * (((2 * π / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * LSeries a s := by
  set ρ := 2 * π / Real.sqrt q with hρdef
  have hρ : 0 < ρ := rate_pos hq
  have hs0 : 0 < s.re := by linarith
  have hp : ∀ i : ℕ, a i = 0 ∨ 0 < ρ * (i : ℝ) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inl (a_zero hb)
    · exact Or.inr (mul_pos hρ (Nat.cast_pos.mpr hi))
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun i : ℕ => a i * (Real.exp (-(ρ * (i : ℝ)) * t) : ℝ)) (theta a q t) := by
    intro t ht
    have h := (summable_term hb hq (mem_Ioi.mp ht)).hasSum
    have hfun : (fun i : ℕ => a i * (Real.exp (-(ρ * (i : ℝ)) * t) : ℝ)) =
        fun n : ℕ => a n * (Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) := by
      funext i
      congr 3
      rw [hρdef]; ring
    rw [hfun]
    exact h
  have hsum : Summable fun i : ℕ => ‖a i‖ / (ρ * (i : ℝ)) ^ s.re := by
    have hg : Summable fun i : ℕ => (6 / ρ ^ s.re) * (i : ℝ) ^ ((3 : ℝ) / 2 - s.re) := by
      refine Summable.mul_left _ (Real.summable_nat_rpow.mpr ?_)
      linarith
    refine Summable.of_norm_bounded hg (fun i => ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [a_zero hb]
      simp only [norm_zero, zero_div, norm_zero]
      positivity
    · have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
      have hρs : 0 < ρ ^ s.re := Real.rpow_pos_of_pos hρ _
      have his : 0 < (i : ℝ) ^ s.re := Real.rpow_pos_of_pos hipos _
      rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow hρ.le hipos.le]
      calc ‖a i‖ / (ρ ^ s.re * (i : ℝ) ^ s.re)
          ≤ (6 * (i : ℝ) ^ ((3 : ℝ) / 2)) / (ρ ^ s.re * (i : ℝ) ^ s.re) :=
            div_le_div_of_nonneg_right (hb i) (by positivity)
        _ = (6 / ρ ^ s.re) * ((i : ℝ) ^ ((3 : ℝ) / 2) / (i : ℝ) ^ s.re) := by
            field_simp
        _ = (6 / ρ ^ s.re) * (i : ℝ) ^ ((3 : ℝ) / 2 - s.re) := by
            rw [Real.rpow_sub hipos]
  have h := hasSum_mellin (a := a) (p := fun i : ℕ => ρ * (i : ℝ)) (F := theta a q) (s := s)
    hp hs0 hF hsum
  have hρc : ((ρ : ℝ) : ℂ) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  have key : ∀ i : ℕ, Complex.Gamma s * a i / (((ρ * (i : ℝ) : ℝ)) : ℂ) ^ s =
      (Complex.Gamma s * ((ρ : ℝ) : ℂ) ^ (-s)) * LSeries.term a s i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [a_zero hb, LSeries.term_zero]
    · have hic : ((i : ℝ) : ℂ) ^ s ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs0)).mpr
          (Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hi).ne')
      rw [LSeries.term_of_ne_zero hi.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hρ.le (Nat.cast_nonneg i), Complex.cpow_neg]
      simp only [Complex.ofReal_natCast] at hic ⊢
      field_simp
  have := h.tsum_eq
  simp_rw [key] at this
  rw [tsum_mul_left] at this
  rw [← this]
  rfl

lemma mellin_theta_split {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hfr : ∀ y : ℝ, 0 < y → theta S q (1 / y) = -((y : ℂ) ^ 2) * theta D q y) (s : ℂ) :
    MellinConvergent (theta S q) s ∧ mellin (theta S q) s = completed S D q s := by
  have hρ := rate_pos hq
  have hcS := theta_continuousOn hS hq
  have hcD := theta_continuousOn hD hq
  have hID : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (1 - s) * theta D q t) (Ioi 1) := by
    have := integrableOn_tail hρ hcD (fun t ht => theta_bound hD hq ht) (2 - s)
    have h : (2 : ℂ) - s - 1 = 1 - s := by ring
    simpa [h] using this
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℂ, K = indicator (Ioc 0 1) (theta S q) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℂ, L = indicator (Ioi 1) (theta S q) := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℝ → ℂ, hh = fun t : ℝ => -((t : ℂ) ^ (1 - s) * theta D q t) := ⟨_, rfl⟩
  have heq : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • K t⁻¹ = indicator (Ici 1) hh t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    by_cases h1 : 1 ≤ t
    · have hmem : t⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ h1⟩
      rw [hK, indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr h1), hhh]
      have := hfr t ht0
      rw [one_div] at this
      rw [this, smul_eq_mul]
      have hc : (t : ℂ) ^ (1 - s) = (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ 2 := by
        have : (1 : ℂ) - s = (-s - 1) + ((2 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne'), Complex.cpow_natCast]
      show _ = -((t : ℂ) ^ (1 - s) * theta D q t)
      rw [hc]; ring
    · have hmem : t⁻¹ ∉ Ioc (0 : ℝ) 1 := by
        intro h
        rcases inv_le_one_iff₀.mp h.2 with h2 | h2
        · linarith
        · exact h1 h2
      rw [hK, indicator_of_notMem hmem, indicator_of_notMem (by simpa using h1)]
      simp
  have hKconv : MellinConvergent K s := by
    have key : MellinConvergent (fun t => K (t ^ (-1 : ℝ))) (-s) := by
      unfold MellinConvergent
      have hind : IntegrableOn (indicator (Ici 1) hh) (Ioi 0) := by
        have h1 : IntegrableOn hh (Ici 1) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi, hhh]; exact hID.neg
        exact ((integrable_indicator_iff measurableSet_Ici).mpr h1).integrableOn
      refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mpr hind
      simp only [Real.rpow_neg_one]
      exact heq t ht
    have := (MellinConvergent.comp_rpow (f := K) (s := -s) (a := -1) (by norm_num)).mp key
    simpa using this
  have hKval : mellin K s = - ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (1 - s) * theta D q t := by
    have h1 := mellin_comp_inv K (-s)
    rw [neg_neg] at h1
    rw [← h1]
    unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => heq t ht),
      setIntegral_indicator measurableSet_Ici]
    have hset : Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith, h⟩
    rw [hset, integral_Ici_eq_integral_Ioi, hhh]
    exact integral_neg _
  have hLconv : MellinConvergent L s := by
    rw [hL]; exact (tail_mellin hρ hcS (fun t ht => theta_bound hS hq ht)).1 s
  have hLval : mellin L s = ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * theta S q t := by
    rw [hL]; exact mellin_indicator_Ioi_one _ s
  have hFKL : ∀ t ∈ Ioi (0 : ℝ), theta S q t = K t + L t := by
    intro t ht
    by_cases h1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
      rw [hK, hL, indicator_of_mem hm, indicator_of_notMem (by simpa using h1), add_zero]
    · have h1 : 1 < t := not_le.mp h1
      have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
      rw [hK, hL, indicator_of_notMem hm, indicator_of_mem (mem_Ioi.mpr h1), zero_add]
  have hadd := hasMellin_add hKconv hLconv
  have hconv : MellinConvergent (theta S q) s := by
    refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mpr hadd.1
    simp only [hFKL t ht]
  refine ⟨hconv, ?_⟩
  have hm : mellin (theta S q) s = mellin (fun t => K t + L t) s := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [hFKL t ht])
  rw [hm, hadd.2, hKval, hLval]
  unfold completed
  simp_rw [mul_comm (theta _ _ _)]
  ring

end ThetaAux

variable {η : Character}

/-- **A level with its dual.** The level's spectral data and CM window (`LevelOf`), plus the dual
coefficients `D(n) = ⟨P_η, B(n) W P_η⟩`, the level `q = p`, and the Fricke identity of the level's theta
function. The Fricke identity holds because quaternion theta series are weight-2 modular forms of level
`p` (Eichler). -/
structure StripLevel (η : Character) extends LevelOf η where
  D : ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  dual_window : ∀ n, n < N → D n = 0
  dual_bound : ∀ n, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
  fricke : ∀ y : ℝ, 0 < y →
    theta toLevel.coeff q (1 / y) = -((y : ℂ) ^ 2) * theta D q y

namespace StripLevel

variable (L : StripLevel η)

/-- The level's continued complex-time evolution, normalized by `c`. -/
def F (s : ℂ) : ℂ :=
  completed L.coeff L.D L.q s / ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ s) * Complex.Gamma s) / L.c

/-- The continued evolution is analytic on `Re s > 0`. `completed` is entire, since
`θ_S, θ_D` decay like `e^{−2πt/√q}` on `[1, ∞)`, and `Γ ≠ 0` there. -/
theorem F_differentiableOn : DifferentiableOn ℂ L.F {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < Real.sqrt L.q / (2 * π) := by
      have := Real.sqrt_pos.mpr L.q_pos
      positivity
    exact_mod_cast this.ne'
  have hcomp : DifferentiableAt ℂ (completed L.coeff L.D L.q) s :=
    ThetaAux.completed_differentiable L.q_pos L.norm_coeff_le L.dual_bound s
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ => (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ z) s :=
    (differentiableAt_id).const_cpow (Or.inl hA)
  have hgam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hne : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s * Complex.Gamma s ≠ 0 :=
    mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs')).mpr hA) (Complex.Gamma_ne_zero_of_re_pos hs')
  unfold StripLevel.F
  exact ((hcomp.div (hpow.mul hgam) hne).div_const _).differentiableWithinAt

/-- The continued evolution is the level's Dirichlet series where that converges (by the Fricke
identity, splitting `∫_0^∞ θ_S t^{s−1}` at `1`). -/
theorem F_eq_LSeries {s : ℂ} (hs : 5 / 2 < s.re) : L.F s = L.c⁻¹ * LSeries L.coeff s := by
  have hs0 : 0 < s.re := by linarith
  have hsplit := (ThetaAux.mellin_theta_split L.q_pos L.norm_coeff_le L.dual_bound L.fricke s).2
  have hE1 := ThetaAux.mellin_theta_eq L.norm_coeff_le L.q_pos hs
  have hρ : 0 < 2 * π / Real.sqrt L.q := ThetaAux.rate_pos L.q_pos
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s =
      (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-s) := by
    have h1 : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) = (((2 * π / Real.sqrt L.q : ℝ) : ℂ))⁻¹ := by
      rw [← Complex.ofReal_inv, inv_div]
    rw [h1, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hρ.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg]
  have hρc : (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-s) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [neg_eq_zero.mp h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  unfold StripLevel.F
  rw [← hsplit, hE1, hA]
  have hc := L.c_ne
  field_simp

end StripLevel

end Bridge.CMStrip

end

end OAI

#print axioms OAI.Bridge.CMStrip.StripLevel.F_differentiableOn
#print axioms OAI.Bridge.CMStrip.StripLevel.F_eq_LSeries
