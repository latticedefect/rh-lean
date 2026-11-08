import Mathlib

/-!
# Clock time: the Euler clock is smooth, and unimodal clock weights forbid short crossings (V69c)

**The clock is `C²`.** `θ = θ₁ + Σ_k (θ_{k+2} - θ_{k+1})` (`rsTheta_eq_tsum`). The increments have derivatives bounded by
`(1 + T²)/(k+1)²` and second derivatives by `2T/(k+1)²` on `|t| < T`, so the series may be differentiated twice
(`hasDerivAt_rsTheta`, `hasDerivAt_rsThetaD`), and `θ''` is continuous (`continuous_rsThetaD2`). The clock speed is at
least the lens rate, `θ'(t) ≥ ½ log (t/2π) - 1/t²` (`rsThetaD_ge`), positive from `t = 7`.

**`Z` is `C¹`.** `Z(t) = Re(e^{iθ(t)} ζ(1/2 + it))` (`hardyZ_eq`), so `hasDerivAt_hardyZ` with continuous derivative.

**Clock time.** In clock time `φ = θ(t)` the critical trail is `∫ e^{-iφ} Y dφ` with the *clock weight* `Y = Z/θ'`.
* `clock_unimodal` (abstract): if `Y ≥ 0` at the ends, `Y > 0` at a turning point `t_p`, `Y` rises before `t_p` and
  falls after it, and the phase sweeps less than a full turn, then `∫ e^{-iφ(t)} φ'(t) Y(t) dt ≠ 0`. Proof: integrate
  by parts against the circle chords `F = i(e^{-iφ} - e^{-iφ(t_p)})` and project on the bisector of their directions;
  every term is `≥ 0`, one is `> 0` (`cl_forward_pos`, `cl_backward_pos`).
* **`clock_unimodal_no_crossing`**: the critical trail has no vanishing integral over a window of clock span `< 2π`
  on which the clock weight `Z/θ'` is unimodal of one sign.
* **`clock_unimodal_nonvacuous`**: such windows exist.
* `clock_unimodal_proj`: the projection form (positive along every direction of an explicit open interval).
* **`common_cone_proj`**, **`common_cone_no_crossing`**: cut a window at its touchdowns into humps; if the
  sign-corrected direction cones of all humps share a direction, there is no vanishing integral (any number of
  touchdowns, any clock span). `common_cone_nonvacuous` (single hump).
* **`clock_one_touchdown_no_crossing`**: with one sign change of `Z` inside and the clock weight unimodal on both
  pieces, there is no vanishing integral of clock span `< 2π` (the two pieces lie in disjoint direction cones).
* **`no_crossing_of_short`** (the clock obstruction as a "no crossing" law) and
  **`no_crossing_of_short_nonvacuous`**: windows of clock turn `≤ π` with no touchdown exist.
-/

open Complex Real Set Filter Topology ComplexConjugate

namespace Generations

/-! ### `θ` as a series of increments -/

/-- The `k`-th increment `θ_{k+2} - θ_{k+1}` of the approximants. -/
noncomputable def thetaInc (k : ℕ) (t : ℝ) : ℝ := thetaSeq (k + 2) t - thetaSeq (k + 1) t

noncomputable def thetaIncD (k : ℕ) (t : ℝ) : ℝ := thetaSeqDeriv (k + 2) t - thetaSeqDeriv (k + 1) t

/-- Second derivative of `thetaSeq n`. -/
noncomputable def thetaSeqDeriv2 (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), 2 * (2 * (j : ℝ) + 1 / 2) * t / ((2 * j + 1 / 2) ^ 2 + t ^ 2) ^ 2

noncomputable def thetaIncD2 (k : ℕ) (t : ℝ) : ℝ := thetaSeqDeriv2 (k + 2) t - thetaSeqDeriv2 (k + 1) t

lemma ct_hasDerivAt_term {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun t => c / (c ^ 2 + t ^ 2)) (-(2 * c * t / (c ^ 2 + t ^ 2) ^ 2)) t := by
  have hd : c ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const t c).div ((hasDerivAt_pow 2 t).const_add (c ^ 2)) hd
  convert h using 1
  norm_num
  ring

lemma hasDerivAt_thetaSeqDeriv (n : ℕ) (t : ℝ) : HasDerivAt (thetaSeqDeriv n) (thetaSeqDeriv2 n t) t := by
  have hs : HasDerivAt (fun t => ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) + 1 / 2) / ((2 * j + 1 / 2) ^ 2 + t ^ 2))
      (∑ j ∈ Finset.range (n + 1), -(2 * (2 * (j : ℝ) + 1 / 2) * t / ((2 * j + 1 / 2) ^ 2 + t ^ 2) ^ 2)) t :=
    HasDerivAt.fun_sum (fun j _ => ct_hasDerivAt_term (by positivity) t)
  have h := ((hasDerivAt_const t (1 / 2 * Real.log n)).sub hs).sub (hasDerivAt_const t (1 / 2 * Real.log π))
  unfold thetaSeqDeriv thetaSeqDeriv2
  convert h using 1
  simp [Finset.sum_neg_distrib]

lemma hasDerivAt_thetaInc (k : ℕ) (t : ℝ) : HasDerivAt (thetaInc k) (thetaIncD k t) t :=
  (hasDerivAt_thetaSeq _ t).sub (hasDerivAt_thetaSeq _ t)

lemma hasDerivAt_thetaIncD (k : ℕ) (t : ℝ) : HasDerivAt (thetaIncD k) (thetaIncD2 k t) t :=
  (hasDerivAt_thetaSeqDeriv _ t).sub (hasDerivAt_thetaSeqDeriv _ t)

lemma thetaInc_zero (k : ℕ) : thetaInc k 0 = 0 := by simp [thetaInc, thetaSeq]

lemma thetaIncD_eq (k : ℕ) (t : ℝ) :
    thetaIncD k t = 1 / 2 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) -
      (2 * ((k : ℝ) + 2) + 1 / 2) / ((2 * ((k : ℝ) + 2) + 1 / 2) ^ 2 + t ^ 2) := by
  unfold thetaIncD thetaSeqDeriv
  rw [show k + 1 + 1 = k + 2 from rfl, Finset.sum_range_succ _ (k + 2)]
  push_cast
  ring

lemma thetaIncD2_eq (k : ℕ) (t : ℝ) :
    thetaIncD2 k t = 2 * (2 * ((k : ℝ) + 2) + 1 / 2) * t / ((2 * ((k : ℝ) + 2) + 1 / 2) ^ 2 + t ^ 2) ^ 2 := by
  unfold thetaIncD2 thetaSeqDeriv2
  rw [show k + 1 + 1 = k + 2 from rfl, Finset.sum_range_succ _ (k + 2)]
  push_cast
  ring

lemma ct_log_bounds (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ∧
    Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [← Real.log_div h2.ne' h1.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (x := ((k : ℝ) + 2) / ((k : ℝ) + 1)) (by positivity)
    have e : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 2) := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (x := ((k : ℝ) + 2) / ((k : ℝ) + 1)) (by positivity)
    have e : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp; ring
    linarith

/-- `0 ≤ θ'_{k+2} - θ'_{k+1} ≤ (1 + t²)/(k+1)²`. -/
lemma thetaIncD_bounds (k : ℕ) (t : ℝ) :
    0 ≤ thetaIncD k t ∧ thetaIncD k t ≤ (1 + t ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  rw [thetaIncD_eq]
  set c : ℝ := 2 * ((k : ℝ) + 2) + 1 / 2 with hc
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcd : 0 < c ^ 2 + t ^ 2 := by positivity
  obtain ⟨hl1, hl2⟩ := ct_log_bounds k
  have hq1 : c / (c ^ 2 + t ^ 2) ≤ 1 / c := by
    rw [div_le_div_iff₀ hcd hc0]; nlinarith [sq_nonneg t]
  have hq2 : (c ^ 2 - t ^ 2) / c ^ 3 ≤ c / (c ^ 2 + t ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hcd]; nlinarith [sq_nonneg (t ^ 2)]
  have e1 : (c ^ 2 - t ^ 2) / c ^ 3 = 1 / c - t ^ 2 / c ^ 3 := by field_simp
  constructor
  · have : 1 / c ≤ 1 / (2 * ((k : ℝ) + 2)) := by
      rw [div_le_div_iff₀ hc0 (by positivity)]; rw [hc]; linarith
    have : 1 / (2 * ((k : ℝ) + 2)) = 1 / 2 * (1 / ((k : ℝ) + 2)) := by field_simp
    linarith
  · have a1 : 1 / 2 * (1 / ((k : ℝ) + 1)) - 1 / c ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [hc]
      have e : 1 / 2 * (1 / ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2) + 1 / 2) =
          5 / (2 * ((k : ℝ) + 1) * (4 * k + 9)) := by field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have a2 : t ^ 2 / c ^ 3 ≤ t ^ 2 / ((k : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      have : (k : ℝ) + 1 ≤ c := by rw [hc]; linarith
      have : 1 ≤ c := by rw [hc]; linarith
      nlinarith [mul_le_mul this this (by linarith) (by linarith)]
    have e2 : (1 + t ^ 2) / ((k : ℝ) + 1) ^ 2 = 1 / ((k : ℝ) + 1) ^ 2 + t ^ 2 / ((k : ℝ) + 1) ^ 2 := by
      rw [add_div]
    linarith

/-- `|θ''_{k+2} - θ''_{k+1}| ≤ 2|t|/(k+1)²`. -/
lemma thetaIncD2_abs_le (k : ℕ) (t : ℝ) : |thetaIncD2 k t| ≤ 2 * |t| / ((k : ℝ) + 1) ^ 2 := by
  rw [thetaIncD2_eq]
  set c : ℝ := 2 * ((k : ℝ) + 2) + 1 / 2 with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hkc : (k : ℝ) + 1 ≤ c := by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc1 : 1 ≤ c := by rw [hc]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (c ^ 2 + t ^ 2) ^ 2), abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hc0]
  have h1 : 2 * c * |t| / (c ^ 2 + t ^ 2) ^ 2 ≤ 2 * c * |t| / (c ^ 2) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg t, sq_nonneg c])
  have h2 : 2 * c * |t| / (c ^ 2) ^ 2 = 2 * |t| / c ^ 3 := by field_simp
  have h3 : 2 * |t| / c ^ 3 ≤ 2 * |t| / ((k : ℝ) + 1) ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_le_mul hkc hkc (by positivity) (by linarith)]
  linarith

lemma ct_summable_sq (C : ℝ) : Summable (fun k : ℕ => C / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine (h.mul_left C).congr (fun k => ?_)
  push_cast
  ring

lemma ct_mem_Ioo (t : ℝ) : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
  ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

lemma ct_zero_mem_Ioo (t : ℝ) : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
  ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩

lemma ct_sq_le_of_mem {y T : ℝ} (hy : y ∈ Ioo (-T) T) : y ^ 2 ≤ T ^ 2 := by
  have : |y| ≤ T := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  nlinarith [abs_nonneg y, sq_abs y]

lemma thetaIncD_norm_le {k : ℕ} {y T : ℝ} (hy : y ∈ Ioo (-T) T) :
    ‖thetaIncD k y‖ ≤ (1 + T ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨h0, h1⟩ := thetaIncD_bounds k y
  rw [Real.norm_of_nonneg h0]
  refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith [ct_sq_le_of_mem hy]

lemma thetaIncD2_norm_le {k : ℕ} {y T : ℝ} (hy : y ∈ Ioo (-T) T) :
    ‖thetaIncD2 k y‖ ≤ 2 * T / ((k : ℝ) + 1) ^ 2 := by
  rw [Real.norm_eq_abs]
  refine (thetaIncD2_abs_le k y).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have : |y| ≤ T := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  linarith

lemma summable_thetaInc (t : ℝ) : Summable (fun k => thetaInc k t) :=
  summable_of_summable_hasDerivAt_of_isPreconnected (ct_summable_sq (1 + (|t| + 1) ^ 2)) isOpen_Ioo
    isPreconnected_Ioo (fun k y _ => hasDerivAt_thetaInc k y) (fun k y hy => thetaIncD_norm_le hy)
    (ct_zero_mem_Ioo t) (by simp only [thetaInc_zero]; exact summable_zero) (ct_mem_Ioo t)

lemma thetaInc_partial (t : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, thetaInc k t = thetaSeq (N + 1) t - thetaSeq 1 t :=
  Finset.sum_range_sub (fun k => thetaSeq (k + 1) t) N

/-- `θ = θ₁ + Σ_k (θ_{k+2} - θ_{k+1})`. -/
lemma rsTheta_eq_tsum (t : ℝ) : rsTheta t = thetaSeq 1 t + ∑' k, thetaInc k t := by
  have h1 := (summable_thetaInc t).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, thetaInc k t) atTop
      (𝓝 (rsTheta t - thetaSeq 1 t)) := by
    simp_rw [thetaInc_partial]
    exact ((tendsto_thetaSeq t).comp (tendsto_add_atTop_nat 1)).sub_const _
  have := tendsto_nhds_unique h1 h2
  linarith

/-- The clock speed `θ'`. -/
noncomputable def rsThetaD (t : ℝ) : ℝ := thetaSeqDeriv 1 t + ∑' k, thetaIncD k t

/-- The clock acceleration `θ''`. -/
noncomputable def rsThetaD2 (t : ℝ) : ℝ := thetaSeqDeriv2 1 t + ∑' k, thetaIncD2 k t

/-- **The Euler clock is differentiable**, with speed `rsThetaD`. -/
theorem hasDerivAt_rsTheta (t : ℝ) : HasDerivAt rsTheta (rsThetaD t) t := by
  have hs := hasDerivAt_tsum_of_isPreconnected (ct_summable_sq (1 + (|t| + 1) ^ 2)) isOpen_Ioo
    isPreconnected_Ioo (fun k y _ => hasDerivAt_thetaInc k y) (fun k y hy => thetaIncD_norm_le hy)
    (ct_zero_mem_Ioo t) (by simp only [thetaInc_zero]; exact summable_zero) (ct_mem_Ioo t)
  have h := (hasDerivAt_thetaSeq 1 t).add hs
  have e : rsTheta = fun z => thetaSeq 1 z + ∑' k, thetaInc k z := funext rsTheta_eq_tsum
  rw [e]
  exact h

lemma summable_thetaIncD_zero : Summable (fun k => thetaIncD k 0) := by
  refine Summable.of_norm_bounded (ct_summable_sq 1) (fun k => ?_)
  obtain ⟨h0, h1⟩ := thetaIncD_bounds k 0
  rw [Real.norm_of_nonneg h0]
  simpa using h1

/-- **The clock speed is differentiable**, with derivative `rsThetaD2`. -/
theorem hasDerivAt_rsThetaD (t : ℝ) : HasDerivAt rsThetaD (rsThetaD2 t) t := by
  have hs := hasDerivAt_tsum_of_isPreconnected (ct_summable_sq (2 * (|t| + 1))) isOpen_Ioo
    isPreconnected_Ioo (fun k y _ => hasDerivAt_thetaIncD k y) (fun k y hy => thetaIncD2_norm_le hy)
    (ct_zero_mem_Ioo t) summable_thetaIncD_zero (ct_mem_Ioo t)
  exact (hasDerivAt_thetaSeqDeriv 1 t).add hs

lemma continuous_thetaSeqDeriv2 (n : ℕ) : Continuous (thetaSeqDeriv2 n) := by
  unfold thetaSeqDeriv2
  refine continuous_finset_sum _ (fun j _ => ?_)
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

/-- **The clock acceleration is continuous.** -/
theorem continuous_rsThetaD2 : Continuous rsThetaD2 := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc : ContinuousOn (fun x => ∑' k, thetaIncD2 k x) (Ioo (-(|t| + 1)) (|t| + 1)) :=
    continuousOn_tsum (fun k => ((continuous_thetaSeqDeriv2 _).sub (continuous_thetaSeqDeriv2 _)).continuousOn)
      (ct_summable_sq (2 * (|t| + 1))) (fun k y hy => thetaIncD2_norm_le hy)
  exact ((continuous_thetaSeqDeriv2 1).continuousAt).add (hc.continuousAt (isOpen_Ioo.mem_nhds (ct_mem_Ioo t)))

lemma continuous_rsTheta : Continuous rsTheta :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rsTheta t).continuousAt

lemma continuous_rsThetaD : Continuous rsThetaD :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rsThetaD t).continuousAt

/-- **The clock runs at least at the lens rate:** `θ'(t) ≥ ½ log (t/2π) - 1/t²` for `t ≥ 1`. -/
theorem rsThetaD_ge {t : ℝ} (ht : 1 ≤ t) : 1 / 2 * Real.log (t / (2 * π)) - 1 / t ^ 2 ≤ rsThetaD t := by
  have h := (hasDerivAt_rsTheta t).tendsto_slope_zero_right
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hr := rsTheta_rate ht (by linarith : t ≤ t + h)
  rw [show t + h - t = h by ring] at hr
  rw [smul_eq_mul, le_inv_mul_iff₀ hh']
  linarith

lemma rsThetaD_pos {t : ℝ} (ht : 7 ≤ t) : 0 < rsThetaD t :=
  lt_of_lt_of_le (cc_rate_pos ht) (rsThetaD_ge (by linarith))

/-! ### `Z` is `C¹` -/

lemma hardyZ_eq (t : ℝ) : (hardyZ t : ℂ) = exp ((rsTheta t : ℂ) * I) * riemannZeta (1 / 2 + t * I) := by
  rw [zeta_crit_eq, heading_eq_exp, ← mul_assoc, ← Complex.exp_add]
  simp

/-- `Z'`. -/
noncomputable def hardyZD (t : ℝ) : ℝ :=
  (exp ((rsTheta t : ℂ) * I) * ((rsThetaD t : ℂ) * I) * riemannZeta (1 / 2 + t * I) +
    exp ((rsTheta t : ℂ) * I) * (deriv riemannZeta (1 / 2 + t * I) * I)).re

theorem hasDerivAt_hardyZ (t : ℝ) : HasDerivAt hardyZ (hardyZD t) t := by
  have he : HasDerivAt (fun t : ℝ => exp ((rsTheta t : ℂ) * I))
      (exp ((rsTheta t : ℂ) * I) * ((rsThetaD t : ℂ) * I)) t :=
    ((hasDerivAt_rsTheta t).ofReal_comp.mul_const I).cexp
  have hz : HasDerivAt (fun t : ℝ => riemannZeta (1 / 2 + t * I)) (deriv riemannZeta (1 / 2 + t * I) * I) t :=
    (differentiableAt_riemannZeta (loop_crit_ne_one t)).hasDerivAt.comp t (loop_hasDerivAt_crit t)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (he.mul hz)
  have e : hardyZ = fun t : ℝ => (exp ((rsTheta t : ℂ) * I) * riemannZeta (1 / 2 + t * I)).re := by
    funext u; rw [← hardyZ_eq, Complex.ofReal_re]
  rw [e]
  convert h2 using 1

lemma continuous_deriv_zeta_crit : Continuous (fun t : ℝ => deriv riemannZeta (1 / 2 + t * I)) := by
  rw [continuous_iff_continuousAt]; intro t
  have hp : Continuous (fun t : ℝ => (1 / 2 : ℂ) + t * I) := by fun_prop
  exact ContinuousAt.comp (g := deriv riemannZeta)
    (loop_analyticAt_zeta (loop_crit_ne_one t)).deriv.continuousAt hp.continuousAt

lemma continuous_hardyZD : Continuous hardyZD := by
  have h1 : Continuous (fun t : ℝ => exp ((rsTheta t : ℂ) * I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_rsTheta).mul continuous_const)
  have h2 : Continuous (fun t : ℝ => (rsThetaD t : ℂ) * I) :=
    (Complex.continuous_ofReal.comp continuous_rsThetaD).mul continuous_const
  exact Complex.continuous_re.comp (((h1.mul h2).mul continuous_zeta_crit).add
    (h1.mul (continuous_deriv_zeta_crit.mul continuous_const)))

/-! ### The clock weight `Y = Z/θ'` -/

/-- The clock weight: `Z` per unit of clock angle. -/
noncomputable def clockW (t : ℝ) : ℝ := hardyZ t / rsThetaD t

/-- Its derivative `(Z'θ' - Zθ'')/θ'²`. -/
noncomputable def clockWD (t : ℝ) : ℝ := (hardyZD t * rsThetaD t - hardyZ t * rsThetaD2 t) / rsThetaD t ^ 2

lemma hasDerivAt_clockW {t : ℝ} (ht : rsThetaD t ≠ 0) : HasDerivAt clockW (clockWD t) t :=
  (hasDerivAt_hardyZ t).div (hasDerivAt_rsThetaD t) ht

lemma continuousOn_clockWD {s : Set ℝ} (hs : ∀ t ∈ s, rsThetaD t ≠ 0) : ContinuousOn clockWD s :=
  (((continuous_hardyZD.mul continuous_rsThetaD).sub (continuous_hardyZ.mul continuous_rsThetaD2)).continuousOn).div
    (continuous_rsThetaD.pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hs t ht))

/-! ### The clock lemma -/

lemma cl_intervalIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hf)

/-- Forward Abel step: a weight `w ≥ 0`, positive past `a`, against a falling `Y` with `Y(a) > 0`, `Y(b) ≥ 0`. -/
lemma cl_forward_pos {Y Y' w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y' t) t) (hY'c : ContinuousOn Y' (Icc a b))
    (hwc : ContinuousOn w (Icc a b)) (hprod : ∀ t ∈ Icc a b, Y' t * w t ≤ 0) (hdec : ∀ t ∈ Ioc a b, Y' t ≤ 0)
    (hwpos : ∀ t ∈ Ioc a b, 0 < w t) (hYa : 0 < Y a) (hYb : 0 ≤ Y b) :
    0 < Y b * w b - ∫ t in a..b, Y' t * w t := by
  have hint : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t => Y' t * w t) MeasureTheory.volume c d := fun c d hac hcd hdb =>
    cl_intervalIntegrable hcd ((hY'c.mul hwc).mono (Icc_subset_Icc hac hdb))
  have hneg : ∀ c d, a ≤ c → c ≤ d → d ≤ b → ∫ t in c..d, Y' t * w t ≤ 0 := by
    intro c d hac hcd hdb
    have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hcd
      (fun u hu => neg_nonneg.mpr (hprod u ⟨hac.trans hu.1, hu.2.trans hdb⟩))
    rw [intervalIntegral.integral_neg] at h
    linarith
  rcases lt_or_eq_of_le hYb with hYb' | hYb'
  · have h1 : 0 < Y b * w b := mul_pos hYb' (hwpos b ⟨hab, le_rfl⟩)
    linarith [hneg a b le_rfl hab.le le_rfl]
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hY a ⟨le_rfl, hab.le⟩).continuousAt.eventually (lt_mem_nhds hYa))
    set c := a + min ε (b - a) / 2 with hc
    have hm1 := min_le_left ε (b - a)
    have hm2 := min_le_right ε (b - a)
    have hmpos : 0 < min ε (b - a) := lt_min hε (by linarith)
    have hac : a < c := by rw [hc]; linarith
    have hcb : c < b := by rw [hc]; linarith
    have hYc : 0 < Y c := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; rw [hc]; linarith)
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcb.le)
      (hwc.mono (Icc_subset_Icc hac.le le_rfl))
    have hm : 0 < w x₀ := hwpos x₀ ⟨by linarith [hx₀.1], hx₀.2⟩
    have hYcont : ContinuousOn (fun t => Y' t * w x₀) (Icc c b) :=
      (hY'c.mono (Icc_subset_Icc hac.le le_rfl)).mul continuousOn_const
    have hle : ∫ t in c..b, Y' t * w t ≤ ∫ t in c..b, Y' t * w x₀ := by
      refine intervalIntegral.integral_mono_on hcb.le (hint c b hac.le hcb.le le_rfl)
        (cl_intervalIntegrable hcb.le hYcont) (fun t ht => ?_)
      have h1 : Y' t ≤ 0 := hdec t ⟨by linarith [ht.1], ht.2⟩
      have h2 : w x₀ ≤ w t := hmin ht
      nlinarith
    have hftc : ∫ t in c..b, Y' t * w x₀ = (Y b - Y c) * w x₀ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hY t (by rw [uIcc_of_le hcb.le] at ht; exact ⟨by linarith [ht.1], ht.2⟩))
        (cl_intervalIntegrable hcb.le (hY'c.mono (Icc_subset_Icc hac.le le_rfl)))]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a c le_rfl hac.le hcb.le)
      (hint c b hac.le hcb.le le_rfl)
    have hac' := hneg a c le_rfl hac.le hcb.le
    rw [← hYb'] at hftc ⊢
    have : 0 < Y c * w x₀ := mul_pos hYc hm
    linarith

/-- Backward Abel step: a weight `w ≥ 0`, positive before `b`, against a rising `Y` with `Y(b) > 0`, `Y(a) ≥ 0`. -/
lemma cl_backward_pos {Y Y' w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y' t) t) (hY'c : ContinuousOn Y' (Icc a b))
    (hwc : ContinuousOn w (Icc a b)) (hprod : ∀ t ∈ Icc a b, 0 ≤ Y' t * w t) (hinc : ∀ t ∈ Ico a b, 0 ≤ Y' t)
    (hwpos : ∀ t ∈ Ico a b, 0 < w t) (hYb : 0 < Y b) (hYa : 0 ≤ Y a) :
    0 < Y a * w a + ∫ t in a..b, Y' t * w t := by
  have hint : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      IntervalIntegrable (fun t => Y' t * w t) MeasureTheory.volume c d := fun c d hac hcd hdb =>
    cl_intervalIntegrable hcd ((hY'c.mul hwc).mono (Icc_subset_Icc hac hdb))
  have hpos : ∀ c d, a ≤ c → c ≤ d → d ≤ b → 0 ≤ ∫ t in c..d, Y' t * w t := fun c d hac hcd hdb =>
    intervalIntegral.integral_nonneg hcd (fun u hu => hprod u ⟨hac.trans hu.1, hu.2.trans hdb⟩)
  rcases lt_or_eq_of_le hYa with hYa' | hYa'
  · have h1 : 0 < Y a * w a := mul_pos hYa' (hwpos a ⟨le_rfl, hab⟩)
    linarith [hpos a b le_rfl hab.le le_rfl]
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hY b ⟨hab.le, le_rfl⟩).continuousAt.eventually (lt_mem_nhds hYb))
    set c := b - min ε (b - a) / 2 with hc
    have hm1 := min_le_left ε (b - a)
    have hm2 := min_le_right ε (b - a)
    have hmpos : 0 < min ε (b - a) := lt_min hε (by linarith)
    have hac : a < c := by rw [hc]; linarith
    have hcb : c < b := by rw [hc]; linarith
    have hYc : 0 < Y c := hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; rw [hc]; linarith)
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hac.le)
      (hwc.mono (Icc_subset_Icc le_rfl hcb.le))
    have hm : 0 < w x₀ := hwpos x₀ ⟨hx₀.1, by linarith [hx₀.2]⟩
    have hYcont : ContinuousOn (fun t => Y' t * w x₀) (Icc a c) :=
      (hY'c.mono (Icc_subset_Icc le_rfl hcb.le)).mul continuousOn_const
    have hle : ∫ t in a..c, Y' t * w x₀ ≤ ∫ t in a..c, Y' t * w t := by
      refine intervalIntegral.integral_mono_on hac.le (cl_intervalIntegrable hac.le hYcont)
        (hint a c le_rfl hac.le hcb.le) (fun t ht => ?_)
      have h1 : 0 ≤ Y' t := hinc t ⟨ht.1, by linarith [ht.2]⟩
      have h2 : w x₀ ≤ w t := hmin ht
      nlinarith
    have hftc : ∫ t in a..c, Y' t * w x₀ = (Y c - Y a) * w x₀ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hY t (by rw [uIcc_of_le hac.le] at ht; exact ⟨ht.1, by linarith [ht.2]⟩))
        (cl_intervalIntegrable hac.le (hY'c.mono (Icc_subset_Icc le_rfl hcb.le)))]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a c le_rfl hac.le hcb.le)
      (hint c b hac.le hcb.le le_rfl)
    have hcb' := hpos c b hac.le hcb.le le_rfl
    rw [← hYa'] at hftc ⊢
    have : 0 < Y c * w x₀ := mul_pos hYc hm
    linarith

lemma cl_re_I_mul_exp (x : ℝ) : (I * exp ((x : ℂ) * I)).re = -Real.sin x := by
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- **The clock lemma, projected form.** Let the phase `φ` rise over `[t₁, t₂]`, and let the weight `Y` rise up to
`t_p` and fall after it, with `Y(t_p) > 0` and `Y ≥ 0` at both ends. Then for every `β` with
`-π/2 + (φ(t_p) - φ(t₁))/2 < β < π/2 - (φ(t₂) - φ(t_p))/2`, the projection of `∫ e^{-iφ} φ' Y` on the direction
`e^{-i(φ(t_p) - β)}` is positive. -/
theorem clock_unimodal_proj {φ φ' Y Y' : ℝ → ℝ} {t₁ tp t₂ β : ℝ} (h1 : t₁ ≤ tp) (h2 : tp ≤ t₂) (h12 : t₁ < t₂)
    (hφ : ∀ t ∈ Icc t₁ t₂, HasDerivAt φ (φ' t) t) (hφ'c : ContinuousOn φ' (Icc t₁ t₂))
    (hmono : StrictMonoOn φ (Icc t₁ t₂))
    (hY : ∀ t ∈ Icc t₁ t₂, HasDerivAt Y (Y' t) t) (hY'c : ContinuousOn Y' (Icc t₁ t₂))
    (hinc : ∀ t ∈ Ico t₁ tp, 0 ≤ Y' t) (hdec : ∀ t ∈ Ioc tp t₂, Y' t ≤ 0)
    (hY1 : 0 ≤ Y t₁) (hY2 : 0 ≤ Y t₂) (hYp : 0 < Y tp)
    (hβ1 : -(π / 2) + (φ tp - φ t₁) / 2 < β) (hβ2 : β < π / 2 - (φ t₂ - φ tp) / 2) :
    0 < (exp (((φ tp - β : ℝ) : ℂ) * I) *
      ∫ t in t₁..t₂, exp (-(φ t : ℂ) * I) * ((φ' t * Y t : ℝ) : ℂ)).re := by
  have hp : tp ∈ Icc t₁ t₂ := ⟨h1, h2⟩
  have ht₁ : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, h12.le⟩
  have ht₂ : t₂ ∈ Icc t₁ t₂ := ⟨h12.le, le_rfl⟩
  have hmon := hmono.monotoneOn
  set L₁ := φ t₂ - φ tp with hL₁
  set L₂ := φ tp - φ t₁ with hL₂
  have hL₁0 : 0 ≤ L₁ := by rw [hL₁]; linarith [hmon hp ht₂ h2]
  have hL₂0 : 0 ≤ L₂ := by rw [hL₂]; linarith [hmon ht₁ hp h1]
  have hsum : L₁ + L₂ < 2 * π := by linarith
  set ω : ℝ → ℝ := fun t => Real.sin (φ t - φ tp + β) - Real.sin β with hω
  have hω_eq : ∀ t, ω t = 2 * Real.sin ((φ t - φ tp) / 2) * Real.cos ((φ t - φ tp) / 2 + β) := by
    intro t
    simp only [hω]
    rw [Real.sin_sub_sin]
    congr 3 <;> ring
  have hωp : ω tp = 0 := by simp [hω]
  -- signs of the projected chord `ω`
  have hωf : ∀ t ∈ Icc tp t₂, 0 ≤ ω t ∧ (tp < t → 0 < ω t) := by
    intro t ht
    have htI : t ∈ Icc t₁ t₂ := ⟨h1.trans ht.1, ht.2⟩
    have hψ0 : 0 ≤ φ t - φ tp := sub_nonneg.mpr (hmon hp htI ht.1)
    have hψ1 : φ t - φ tp ≤ L₁ := by rw [hL₁]; linarith [hmon htI ht₂ ht.2]
    have hcos : 0 < Real.cos ((φ t - φ tp) / 2 + β) := by
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hω_eq]
    constructor
    · have : 0 ≤ Real.sin ((φ t - φ tp) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact mul_nonneg (mul_nonneg (by norm_num) this) hcos.le
    · intro htp
      have hψpos : 0 < φ t - φ tp := sub_pos.mpr (hmono hp htI htp)
      have : 0 < Real.sin ((φ t - φ tp) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact mul_pos (mul_pos (by norm_num) this) hcos
  have hωb : ∀ t ∈ Icc t₁ tp, ω t ≤ 0 ∧ (t < tp → ω t < 0) := by
    intro t ht
    have htI : t ∈ Icc t₁ t₂ := ⟨ht.1, ht.2.trans h2⟩
    have hψ0 : φ t - φ tp ≤ 0 := sub_nonpos.mpr (hmon htI hp ht.2)
    have hψ1 : -L₂ ≤ φ t - φ tp := by rw [hL₂]; linarith [hmon ht₁ htI ht.1]
    have hcos : 0 < Real.cos ((φ t - φ tp) / 2 + β) := by
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hω_eq]
    constructor
    · have : Real.sin ((φ t - φ tp) / 2) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      nlinarith
    · intro htp
      have hψneg : φ t - φ tp < 0 := sub_neg.mpr (hmono htI hp htp)
      have : Real.sin ((φ t - φ tp) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      nlinarith
  -- continuity
  have hφc : ContinuousOn φ (Icc t₁ t₂) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hωc : ContinuousOn ω (Icc t₁ t₂) :=
    ((Real.continuous_sin.comp_continuousOn ((hφc.sub continuousOn_const).add continuousOn_const)).sub
      continuousOn_const)
  -- the circle chord and integration by parts
  set F : ℝ → ℂ := fun t => I * (exp (-(φ t : ℂ) * I) - exp (-(φ tp : ℂ) * I)) with hF
  have hFd : ∀ t ∈ Icc t₁ t₂, HasDerivAt F (exp (-(φ t : ℂ) * I) * (φ' t : ℂ)) t := by
    intro t ht
    have h := ((((hφ t ht).ofReal_comp).neg.mul_const I).cexp.sub_const (exp (-(φ tp : ℂ) * I))).const_mul I
    convert h using 1
    linear_combination (exp (-(φ t : ℂ) * I) * (φ' t : ℂ)) * I_sq
  have hu' : IntervalIntegrable (fun t => (Y' t : ℂ)) MeasureTheory.volume t₁ t₂ :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h12.le]; exact Complex.continuous_ofReal.comp_continuousOn hY'c)
  have hv' : IntervalIntegrable (fun t => exp (-(φ t : ℂ) * I) * (φ' t : ℂ)) MeasureTheory.volume t₁ t₂ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12.le]
    exact (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hφc).neg.mul continuousOn_const)).mul
      (Complex.continuous_ofReal.comp_continuousOn hφ'c)
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := t₁) (b := t₂) (u := fun t => (Y t : ℂ))
    (u' := fun t => (Y' t : ℂ)) (v := F) (v' := fun t => exp (-(φ t : ℂ) * I) * (φ' t : ℂ))
    (fun t ht => (hY t (by rwa [uIcc_of_le h12.le] at ht)).ofReal_comp)
    (fun t ht => hFd t (by rwa [uIcc_of_le h12.le] at ht)) hu' hv'
  have hcongr : ∫ t in t₁..t₂, exp (-(φ t : ℂ) * I) * ((φ' t * Y t : ℝ) : ℂ) =
      ∫ t in t₁..t₂, (Y t : ℂ) * (exp (-(φ t : ℂ) * I) * (φ' t : ℂ)) :=
    intervalIntegral.integral_congr (fun t _ => by push_cast; ring)
  rw [hcongr, hIBP]
  -- project on the direction `e^{-i(φ(t_p) - β)}`
  set κ : ℂ := exp (((φ tp - β : ℝ) : ℂ) * I) with hκ
  have hre : ∀ t, (κ * F t).re = ω t := by
    intro t
    have e1 : κ * exp (-(φ t : ℂ) * I) = exp (((φ tp - β - φ t : ℝ) : ℂ) * I) := by
      rw [hκ, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : κ * exp (-(φ tp : ℂ) * I) = exp (((-β : ℝ) : ℂ) * I) := by
      rw [hκ, ← Complex.exp_add]; congr 1; push_cast; ring
    have e : κ * F t = I * (κ * exp (-(φ t : ℂ) * I)) - I * (κ * exp (-(φ tp : ℂ) * I)) := by
      simp only [hF]; ring
    rw [e, e1, e2, Complex.sub_re, cl_re_I_mul_exp, cl_re_I_mul_exp, Real.sin_neg]
    simp only [hω]
    rw [show φ t - φ tp + β = -(φ tp - β - φ t) by ring, Real.sin_neg]
    ring
  have hint : IntervalIntegrable (fun t => κ * ((Y' t : ℂ) * F t)) MeasureTheory.volume t₁ t₂ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12.le]
    refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hY'c).mul ?_)
    exact continuousOn_const.mul ((Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hφc).neg.mul continuousOn_const)).sub continuousOn_const)
  have hproj : (κ * ∫ t in t₁..t₂, (Y' t : ℂ) * F t).re = ∫ t in t₁..t₂, Y' t * ω t := by
    rw [← intervalIntegral.integral_const_mul]
    have hc := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [show κ * ((Y' t : ℂ) * F t) = (Y' t : ℂ) * (κ * F t) by ring, Complex.re_ofReal_mul, hre]
  simp only [mul_sub, Complex.sub_re]
  rw [hproj, show κ * ((Y t₂ : ℂ) * F t₂) = (Y t₂ : ℂ) * (κ * F t₂) by ring,
    show κ * ((Y t₁ : ℂ) * F t₁) = (Y t₁ : ℂ) * (κ * F t₁) by ring, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, hre, hre]
  -- split at the turning point
  have hYω : ContinuousOn (fun t => Y' t * ω t) (Icc t₁ t₂) := hY'c.mul hωc
  have hi1 := cl_intervalIntegrable h1 (hYω.mono (Icc_subset_Icc le_rfl h2))
  have hi2 := cl_intervalIntegrable h2 (hYω.mono (Icc_subset_Icc h1 le_rfl))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  -- forward bracket
  have hprodf : ∀ t ∈ Icc tp t₂, Y' t * ω t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hωp, mul_zero]
    · have := hdec t ⟨h, ht.2⟩; have := (hωf t ht).1; nlinarith
  have hA : 0 ≤ Y t₂ * ω t₂ - ∫ t in tp..t₂, Y' t * ω t := by
    have h0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h2 (fun u hu => neg_nonneg.mpr (hprodf u hu))
    rw [intervalIntegral.integral_neg] at h0
    have := mul_nonneg hY2 (hωf t₂ ⟨h2, le_rfl⟩).1
    linarith
  -- backward bracket, with the weight `-ω`
  have hprodb : ∀ t ∈ Icc t₁ tp, 0 ≤ Y' t * -ω t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hωp, neg_zero, mul_zero]
    · have := hinc t ⟨ht.1, h⟩; have := (hωb t ht).1; nlinarith
  have hB : 0 ≤ Y t₁ * -ω t₁ + ∫ t in t₁..tp, Y' t * -ω t := by
    have h0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h1 (fun u hu => hprodb u hu)
    have := mul_nonneg hY1 (neg_nonneg.mpr (hωb t₁ ⟨le_rfl, h1⟩).1)
    linarith
  have hBeq : ∫ t in t₁..tp, Y' t * -ω t = -∫ t in t₁..tp, Y' t * ω t := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
  rcases eq_or_lt_of_le h2 with h2' | h2'
  · -- `t_p = t₂`: the rising side is strict
    have h1' : t₁ < tp := by rw [h2']; exact h12
    have hstrict := cl_backward_pos (w := fun t => -ω t) h1'
      (fun t ht => hY t ⟨ht.1, ht.2.trans h2⟩) (hY'c.mono (Icc_subset_Icc le_rfl h2))
      ((hωc.mono (Icc_subset_Icc le_rfl h2)).neg) hprodb hinc
      (fun t ht => neg_pos.mpr ((hωb t ⟨ht.1, ht.2.le⟩).2 ht.2)) hYp hY1
    simp only at hstrict
    rw [hBeq] at hstrict hB
    linarith
  · have hstrict := cl_forward_pos (w := ω) h2' (fun t ht => hY t ⟨h1.trans ht.1, ht.2⟩)
      (hY'c.mono (Icc_subset_Icc h1 le_rfl)) (hωc.mono (Icc_subset_Icc h1 le_rfl)) hprodf hdec
      (fun t ht => (hωf t ⟨ht.1.le, ht.2⟩).2 ht.1) hYp hY2
    rw [hBeq] at hB
    linarith

/-- **The clock lemma.** If the phase rises by less than a full turn and the weight is unimodal as above, then
`∫_{t₁}^{t₂} e^{-iφ(t)} φ'(t) Y(t) dt ≠ 0` (project on the bisector `β = (L₂ - L₁)/4`). -/
theorem clock_unimodal {φ φ' Y Y' : ℝ → ℝ} {t₁ tp t₂ : ℝ} (h1 : t₁ ≤ tp) (h2 : tp ≤ t₂) (h12 : t₁ < t₂)
    (hφ : ∀ t ∈ Icc t₁ t₂, HasDerivAt φ (φ' t) t) (hφ'c : ContinuousOn φ' (Icc t₁ t₂))
    (hmono : StrictMonoOn φ (Icc t₁ t₂)) (hΦ : φ t₂ - φ t₁ < 2 * π)
    (hY : ∀ t ∈ Icc t₁ t₂, HasDerivAt Y (Y' t) t) (hY'c : ContinuousOn Y' (Icc t₁ t₂))
    (hinc : ∀ t ∈ Ico t₁ tp, 0 ≤ Y' t) (hdec : ∀ t ∈ Ioc tp t₂, Y' t ≤ 0)
    (hY1 : 0 ≤ Y t₁) (hY2 : 0 ≤ Y t₂) (hYp : 0 < Y tp) :
    ∫ t in t₁..t₂, exp (-(φ t : ℂ) * I) * ((φ' t * Y t : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have h := clock_unimodal_proj (β := ((φ tp - φ t₁) - (φ t₂ - φ tp)) / 4) h1 h2 h12 hφ hφ'c hmono hY hY'c
    hinc hdec hY1 hY2 hYp (by linarith) (by linarith)
  rw [h0, mul_zero, Complex.zero_re] at h
  exact lt_irrefl _ h

/-! ### The critical trail in clock time -/

lemma cl_trail_clock {t₁ t₂ s : ℝ} (h7 : 7 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ t in t₁..t₂, exp (-(rsTheta t : ℂ) * I) * ((rsThetaD t * (s * clockW t) : ℝ) : ℂ) =
      (s : ℂ) * ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le h12] at ht
  have hd : rsThetaD t ≠ 0 := (rsThetaD_pos (h7.trans ht.1)).ne'
  have e : rsThetaD t * (s * clockW t) = s * hardyZ t := by
    unfold clockW; field_simp
  rw [e, zeta_crit_eq, heading_eq_exp]
  push_cast
  ring

/-- **Unimodal clock weights forbid short crossings.** If over `[t₁, t₂]` (`t₁ ≥ 7`) the clock turns by less than a
full turn and the clock weight `s · Z/θ'` rises to a positive value at `t_p` and falls after it, staying `≥ 0` at both
ends, the critical trail has no vanishing integral over `[t₁, t₂]`. -/
theorem clock_unimodal_no_crossing {s t₁ tp t₂ : ℝ} (h7 : 7 ≤ t₁) (h1 : t₁ ≤ tp) (h2 : tp ≤ t₂) (h12 : t₁ < t₂)
    (hΦ : rsTheta t₂ - rsTheta t₁ < 2 * π)
    (hinc : ∀ t ∈ Ico t₁ tp, 0 ≤ s * clockWD t) (hdec : ∀ t ∈ Ioc tp t₂, s * clockWD t ≤ 0)
    (hY1 : 0 ≤ s * clockW t₁) (hY2 : 0 ≤ s * clockW t₂) (hYp : 0 < s * clockW tp) :
    ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) ≠ 0 := by
  have hne : ∀ t ∈ Icc t₁ t₂, rsThetaD t ≠ 0 := fun t ht => (rsThetaD_pos (h7.trans ht.1)).ne'
  have h := clock_unimodal (φ := rsTheta) (φ' := rsThetaD) (Y := fun t => s * clockW t)
    (Y' := fun t => s * clockWD t) h1 h2 h12 (fun t _ => hasDerivAt_rsTheta t) continuous_rsThetaD.continuousOn
    (fun a ha b hb hab => cc_theta_lt (h7.trans ha.1) hab) hΦ
    (fun t ht => (hasDerivAt_clockW (hne t ht)).const_mul s)
    (continuousOn_const.mul (continuousOn_clockWD hne)) hinc hdec hY1 hY2 hYp
  rw [cl_trail_clock h7 h12.le] at h
  intro h0
  rw [h0, mul_zero] at h
  exact h rfl

/-- **One touchdown, unimodal pieces: no short crossing.** Let `Z` change sign once inside `[t₁, t₂]`, at `γ`
(`clockW γ = 0`), with the clock weight `s · Z/θ'` unimodal and `≥ 0` on `[t₁, γ]` (peak at `p_A`) and `-s · Z/θ'`
unimodal and `≥ 0` on `[γ, t₂]` (peak at `p_B`). If the clock turns by less than a full turn, the critical trail has
no vanishing integral over `[t₁, t₂]`: the two pieces' integrals lie in disjoint direction cones. -/
theorem clock_one_touchdown_no_crossing {s t₁ pA γ pB t₂ : ℝ} (h7 : 7 ≤ t₁) (h1 : t₁ ≤ pA) (h2 : pA ≤ γ)
    (h3 : γ ≤ pB) (h4 : pB ≤ t₂) (hΦ : rsTheta t₂ - rsTheta t₁ < 2 * π)
    (hincA : ∀ t ∈ Ico t₁ pA, 0 ≤ s * clockWD t) (hdecA : ∀ t ∈ Ioc pA γ, s * clockWD t ≤ 0)
    (hincB : ∀ t ∈ Ico γ pB, 0 ≤ -s * clockWD t) (hdecB : ∀ t ∈ Ioc pB t₂, -s * clockWD t ≤ 0)
    (hY1 : 0 ≤ s * clockW t₁) (hYγ : clockW γ = 0) (hY2 : 0 ≤ -s * clockW t₂)
    (hpA : 0 < s * clockW pA) (hpB : 0 < -s * clockW pB) :
    ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) ≠ 0 := by
  have hpAγ : pA < γ := lt_of_le_of_ne h2 (by rintro rfl; rw [hYγ, mul_zero] at hpA; exact lt_irrefl _ hpA)
  have hγpB : γ < pB := lt_of_le_of_ne h3 (by rintro rfl; rw [hYγ, mul_zero] at hpB; exact lt_irrefl _ hpB)
  have h1γ : t₁ < γ := lt_of_le_of_lt h1 hpAγ
  have hγ2 : γ < t₂ := lt_of_lt_of_le hγpB h4
  have h7γ : 7 ≤ γ := by linarith
  have hθ : ∀ a b, t₁ ≤ a → a < b → rsTheta a < rsTheta b := fun a b ha hab => cc_theta_lt (h7.trans ha) hab
  have hmon : ∀ a b, t₁ ≤ a → a ≤ b → rsTheta a ≤ rsTheta b := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (hθ a b ha h).le
  have e1 := hmon t₁ pA le_rfl h1
  have e2 := hθ pA γ h1 hpAγ
  have e3 := hθ γ pB (by linarith) hγpB
  have e4 := hmon pB t₂ (by linarith) h4
  have hpi := Real.pi_pos
  -- a common projection direction
  set lA := -(π / 2) + (rsTheta pA - rsTheta t₁) / 2 with hlA
  set uA := π / 2 - (rsTheta γ - rsTheta pA) / 2 with huA
  set lB := π / 2 + (rsTheta pB - rsTheta γ) / 2 - (rsTheta pB - rsTheta pA) with hlB
  set uB := 3 * π / 2 - (rsTheta t₂ - rsTheta pB) / 2 - (rsTheta pB - rsTheta pA) with huB
  have hlohi : max lA lB < min uA uB :=
    max_lt (lt_min (by rw [hlA, huA]; linarith) (by rw [hlA, huB]; linarith))
      (lt_min (by rw [hlB, huA]; linarith) (by rw [hlB, huB]; linarith))
  set βA := (max lA lB + min uA uB) / 2 with hβA
  have hb1 : lA < βA := by have := le_max_left lA lB; rw [hβA]; linarith
  have hb2 : βA < uA := by have := min_le_left uA uB; rw [hβA]; linarith
  have hb3 : lB < βA := by have := le_max_right lA lB; rw [hβA]; linarith
  have hb4 : βA < uB := by have := min_le_right uA uB; rw [hβA]; linarith
  have hne : ∀ t, 7 ≤ t → rsThetaD t ≠ 0 := fun t ht => (rsThetaD_pos ht).ne'
  -- piece A
  have hA := clock_unimodal_proj (φ := rsTheta) (φ' := rsThetaD) (Y := fun t => s * clockW t)
    (Y' := fun t => s * clockWD t) (β := βA) h1 hpAγ.le h1γ (fun t _ => hasDerivAt_rsTheta t)
    continuous_rsThetaD.continuousOn (fun a ha b hb hab => hθ a b ha.1 hab)
    (fun t ht => (hasDerivAt_clockW (hne t (h7.trans ht.1))).const_mul s)
    (continuousOn_const.mul (continuousOn_clockWD (fun t ht => hne t (h7.trans ht.1)))) hincA hdecA hY1
    (by simp [hYγ]) hpA hb1 hb2
  rw [cl_trail_clock h7 h1γ.le] at hA
  -- piece B, projected on the opposite direction
  have hB := clock_unimodal_proj (φ := rsTheta) (φ' := rsThetaD) (Y := fun t => -s * clockW t)
    (Y' := fun t => -s * clockWD t) (β := rsTheta pB - rsTheta pA + βA - π) hγpB.le h4 hγ2
    (fun t _ => hasDerivAt_rsTheta t) continuous_rsThetaD.continuousOn
    (fun a ha b hb hab => hθ a b (by linarith [ha.1]) hab)
    (fun t ht => (hasDerivAt_clockW (hne t (h7γ.trans ht.1))).const_mul (-s))
    (continuousOn_const.mul (continuousOn_clockWD (fun t ht => hne t (h7γ.trans ht.1)))) hincB hdecB
    (by simp [hYγ]) hY2 hpB (by rw [hlB] at hb3; linarith) (by rw [huB] at hb4; linarith)
  rw [cl_trail_clock h7γ hγ2.le] at hB
  have hκ : exp (((rsTheta pB - (rsTheta pB - rsTheta pA + βA - π) : ℝ) : ℂ) * I) =
      -exp (((rsTheta pA - βA : ℝ) : ℂ) * I) := by
    rw [show rsTheta pB - (rsTheta pB - rsTheta pA + βA - π) = (rsTheta pA - βA) + π by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hκ] at hB
  intro h0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (continuous_zeta_crit.intervalIntegrable (μ := MeasureTheory.volume) t₁ γ)
    (continuous_zeta_crit.intervalIntegrable (μ := MeasureTheory.volume) γ t₂)
  rw [h0] at hsplit
  have hIB : ∫ u in γ..t₂, riemannZeta (1 / 2 + u * I) = -∫ u in t₁..γ, riemannZeta (1 / 2 + u * I) := by
    linear_combination hsplit
  rw [hIB] at hB
  have e : -exp (((rsTheta pA - βA : ℝ) : ℂ) * I) * (((-s : ℝ) : ℂ) * -∫ u in t₁..γ, riemannZeta (1 / 2 + u * I)) =
      -(exp (((rsTheta pA - βA : ℝ) : ℂ) * I) * ((s : ℂ) * ∫ u in t₁..γ, riemannZeta (1 / 2 + u * I))) := by
    push_cast; ring
  rw [e, Complex.neg_re] at hB
  linarith

/-! ### The common-cone law -/

lemma cc_sp_mono {sp : ℕ → ℝ} {K : ℕ} (hlt : ∀ j < K, sp j < sp (j + 1)) : ∀ j ≤ K, sp 0 ≤ sp j := by
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ n ih => exact (ih (by omega)).trans (hlt n (by omega)).le

/-- **The common-cone law, projected form.** Cut `[s₀, s_K]` into `K` pieces `[s_j, s_{j+1}]` on which the
sign-corrected clock weight `(-1)^j σ Z/θ'` is unimodal (peak `p_j`, positive there, `≥ 0` at the cuts). Each piece's
integral has positive projection on `e^{-iγ}` whenever `(θ(p_j) + θ(s_{j+1}))/2 - π/2 < γ + jπ <
(θ(p_j) + θ(s_j))/2 + π/2`. If one `γ` serves every piece, the projection of `σ ∫ ζ` over the whole window is
positive. -/
theorem common_cone_proj {K : ℕ} (hK : 0 < K) {sp pk : ℕ → ℝ} {σ γ : ℝ} (h7 : 7 ≤ sp 0)
    (hlt : ∀ j < K, sp j < sp (j + 1)) (hp1 : ∀ j < K, sp j ≤ pk j) (hp2 : ∀ j < K, pk j ≤ sp (j + 1))
    (hinc : ∀ j < K, ∀ t ∈ Ico (sp j) (pk j), 0 ≤ (-1) ^ j * σ * clockWD t)
    (hdec : ∀ j < K, ∀ t ∈ Ioc (pk j) (sp (j + 1)), (-1) ^ j * σ * clockWD t ≤ 0)
    (hend1 : ∀ j < K, 0 ≤ (-1) ^ j * σ * clockW (sp j))
    (hend2 : ∀ j < K, 0 ≤ (-1) ^ j * σ * clockW (sp (j + 1)))
    (hpeak : ∀ j < K, 0 < (-1) ^ j * σ * clockW (pk j))
    (hc1 : ∀ j < K, (rsTheta (pk j) + rsTheta (sp (j + 1))) / 2 - π / 2 < γ + j * π)
    (hc2 : ∀ j < K, γ + j * π < (rsTheta (pk j) + rsTheta (sp j)) / 2 + π / 2) :
    0 < (exp ((γ : ℂ) * I) * ((σ : ℂ) * ∫ u in sp 0..sp K, riemannZeta (1 / 2 + u * I))).re := by
  have hmono := cc_sp_mono hlt
  have hpiece : ∀ j < K, 0 < (exp ((γ : ℂ) * I) *
      ((σ : ℂ) * ∫ u in sp j..sp (j + 1), riemannZeta (1 / 2 + u * I))).re := by
    intro j hj
    have h7j : 7 ≤ sp j := h7.trans (hmono j hj.le)
    have hne : ∀ t, sp j ≤ t → rsThetaD t ≠ 0 := fun t ht => (rsThetaD_pos (h7j.trans ht)).ne'
    have h := clock_unimodal_proj (φ := rsTheta) (φ' := rsThetaD) (Y := fun t => ((-1) ^ j * σ) * clockW t)
      (Y' := fun t => ((-1) ^ j * σ) * clockWD t) (β := rsTheta (pk j) - (γ + j * π))
      (hp1 j hj) (hp2 j hj) (hlt j hj) (fun t _ => hasDerivAt_rsTheta t) continuous_rsThetaD.continuousOn
      (fun a ha b hb hab => cc_theta_lt (h7j.trans ha.1) hab)
      (fun t ht => (hasDerivAt_clockW (hne t ht.1)).const_mul _)
      (continuousOn_const.mul (continuousOn_clockWD (fun t ht => hne t ht.1)))
      (hinc j hj) (hdec j hj) (hend1 j hj) (hend2 j hj) (hpeak j hj)
      (by linarith [hc2 j hj]) (by linarith [hc1 j hj])
    rw [cl_trail_clock h7j (hlt j hj).le] at h
    have e : exp (((rsTheta (pk j) - (rsTheta (pk j) - (γ + j * π)) : ℝ) : ℂ) * I) *
        ((((-1) ^ j * σ : ℝ) : ℂ) * ∫ u in sp j..sp (j + 1), riemannZeta (1 / 2 + u * I)) =
        exp ((γ : ℂ) * I) * ((σ : ℂ) * ∫ u in sp j..sp (j + 1), riemannZeta (1 / 2 + u * I)) := by
      rw [show rsTheta (pk j) - (rsTheta (pk j) - (γ + j * π)) = γ + j * π by ring]
      push_cast
      rw [add_mul, Complex.exp_add, show (j : ℂ) * π * I = (j : ℕ) * (π * I) by ring, Complex.exp_nat_mul,
        Complex.exp_pi_mul_I]
      have h1 : ((-1 : ℂ) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (exp ((γ : ℂ) * I) * ((σ : ℂ) * ∫ u in sp j..sp (j + 1), riemannZeta (1 / 2 + u * I))) * h1
    rw [e] at h
    exact h
  have hint : ∀ k < K, IntervalIntegrable (fun u : ℝ => riemannZeta (1 / 2 + u * I)) MeasureTheory.volume
      (sp k) (sp (k + 1)) := fun k _ => continuous_zeta_crit.intervalIntegrable _ _
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint, Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_pos (fun j hj => hpiece j (Finset.mem_range.mp hj)) (Finset.nonempty_range_iff.mpr hK.ne')

/-- **The common-cone law.** If the sign-corrected direction cones of all humps of a window share a direction, the
critical trail has no vanishing integral over the window. -/
theorem common_cone_no_crossing {K : ℕ} (hK : 0 < K) {sp pk : ℕ → ℝ} {σ γ : ℝ} (h7 : 7 ≤ sp 0)
    (hlt : ∀ j < K, sp j < sp (j + 1)) (hp1 : ∀ j < K, sp j ≤ pk j) (hp2 : ∀ j < K, pk j ≤ sp (j + 1))
    (hinc : ∀ j < K, ∀ t ∈ Ico (sp j) (pk j), 0 ≤ (-1) ^ j * σ * clockWD t)
    (hdec : ∀ j < K, ∀ t ∈ Ioc (pk j) (sp (j + 1)), (-1) ^ j * σ * clockWD t ≤ 0)
    (hend1 : ∀ j < K, 0 ≤ (-1) ^ j * σ * clockW (sp j))
    (hend2 : ∀ j < K, 0 ≤ (-1) ^ j * σ * clockW (sp (j + 1)))
    (hpeak : ∀ j < K, 0 < (-1) ^ j * σ * clockW (pk j))
    (hc1 : ∀ j < K, (rsTheta (pk j) + rsTheta (sp (j + 1))) / 2 - π / 2 < γ + j * π)
    (hc2 : ∀ j < K, γ + j * π < (rsTheta (pk j) + rsTheta (sp j)) / 2 + π / 2) :
    ∫ u in sp 0..sp K, riemannZeta (1 / 2 + u * I) ≠ 0 := by
  intro h0
  have h := common_cone_proj hK h7 hlt hp1 hp2 hinc hdec hend1 hend2 hpeak hc1 hc2
  rw [h0, mul_zero, mul_zero, Complex.zero_re] at h
  exact lt_irrefl _ h

/-! ### Non-vacuity -/

/-- Some height `t₀ > 8` has `Z(t₀) ≠ 0` (zeros of ζ are isolated). -/
lemma exists_hardyZ_ne_zero : ∃ t₀ : ℝ, 8 < t₀ ∧ hardyZ t₀ ≠ 0 := by
  set ρ : ℂ := 1 / 2 + ((8 : ℝ) : ℂ) * I with hρ
  have h1 : ρ ≠ 1 := loop_crit_ne_one 8
  rcases (loop_analyticAt_zeta h1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (analyticOrderAt_eq_top.mpr h) (analyticOrderAt_zeta_ne_top h1)
  · rw [eventually_nhdsWithin_iff] at h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨8 + ε / 2, by linarith, fun hZ => ?_⟩
    have hdist : dist (1 / 2 + ((8 + ε / 2 : ℝ) : ℂ) * I) ρ < ε := by
      rw [dist_eq_norm, hρ, show 1 / 2 + ((8 + ε / 2 : ℝ) : ℂ) * I - (1 / 2 + ((8 : ℝ) : ℂ) * I) =
        ((ε / 2 : ℝ) : ℂ) * I by push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hne : (1 / 2 + ((8 + ε / 2 : ℝ) : ℂ) * I) ∈ ({ρ}ᶜ : Set ℂ) := by
      intro hmem
      have := congrArg Complex.im (Set.mem_singleton_iff.mp hmem)
      simp [hρ] at this
      linarith
    apply hball hdist hne
    rw [zeta_crit_eq, hZ, Complex.ofReal_zero, mul_zero]

/-- **The clock-unimodal law is not vacuous:** some window satisfies all its hypotheses. -/
theorem clock_unimodal_nonvacuous : ∃ s t₁ tp t₂ : ℝ, 7 ≤ t₁ ∧ t₁ ≤ tp ∧ tp ≤ t₂ ∧ t₁ < t₂ ∧
    rsTheta t₂ - rsTheta t₁ < 2 * π ∧ (∀ t ∈ Ico t₁ tp, 0 ≤ s * clockWD t) ∧
    (∀ t ∈ Ioc tp t₂, s * clockWD t ≤ 0) ∧ 0 ≤ s * clockW t₁ ∧ 0 ≤ s * clockW t₂ ∧ 0 < s * clockW tp := by
  obtain ⟨t₀, ht₀, hZ⟩ := exists_hardyZ_ne_zero
  set s := hardyZ t₀ with hs
  have hθ0 : 0 < rsThetaD t₀ := rsThetaD_pos (by linarith)
  have hg0 : 0 < s * clockW t₀ := by
    unfold clockW; rw [← mul_div_assoc]; exact div_pos (mul_self_pos.mpr hZ) hθ0
  -- `s · Y > 0` and the clock moves by `< π` near `t₀`
  have hgc : ContinuousAt (fun t => s * clockW t) t₀ :=
    (continuousAt_const.mul (hasDerivAt_clockW hθ0.ne').continuousAt)
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.mp (hgc.eventually (lt_mem_nhds hg0))
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.continuousAt_iff.mp (continuous_rsTheta.continuousAt (x := t₀)) π Real.pi_pos
  set δ := min (min δ₁ δ₂) 1 with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 := min_le_right _ _
  have hin : ∀ t, |t - t₀| < δ → 0 < s * clockW t ∧ |rsTheta t - rsTheta t₀| < π ∧ 7 < t := by
    intro t ht
    refine ⟨hb1 (by rw [Real.dist_eq]; linarith), ?_, ?_⟩
    · have := hb2 (by rw [Real.dist_eq]; linarith : dist t t₀ < δ₂); rwa [Real.dist_eq] at this
    · linarith [neg_abs_le (t - t₀)]
  have hΦ : ∀ a b, |a - t₀| < δ → |b - t₀| < δ → rsTheta b - rsTheta a < 2 * π := by
    intro a b ha hb
    have h1 := (hin a ha).2.1; have h2 := (hin b hb).2.1
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  by_cases hex : ∃ t' ∈ Ioo (t₀ - δ) (t₀ + δ), clockWD t' ≠ 0
  · obtain ⟨t', ht', hY'⟩ := hex
    have ht'abs : |t' - t₀| < δ := abs_lt.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hθ' : rsThetaD t' ≠ 0 := (rsThetaD_pos (by linarith [(hin t' ht'abs).2.2])).ne'
    have hsY' : s * clockWD t' ≠ 0 := mul_ne_zero hZ hY'
    have hc' : ContinuousAt (fun t => s * clockWD t) t' :=
      continuousAt_const.mul ((continuousOn_clockWD (s := Ioi 7)
        (fun t ht => (rsThetaD_pos (le_of_lt ht)).ne')).continuousAt
        (isOpen_Ioi.mem_nhds (by linarith [(hin t' ht'abs).2.2] : (7 : ℝ) < t')))
    set r := min (t' - (t₀ - δ)) ((t₀ + δ) - t') with hr
    have hrpos : 0 < r := lt_min (by linarith [ht'.1]) (by linarith [ht'.2])
    rcases lt_or_gt_of_ne hsY' with hneg | hpos
    · obtain ⟨δ₃, hδ₃, hb3⟩ := Metric.eventually_nhds_iff.mp (hc'.eventually (gt_mem_nhds hneg))
      set η := min δ₃ r / 2 with hη
      have hηpos : 0 < η := by positivity
      have hη3 : η < δ₃ := by rw [hη]; linarith [min_le_left δ₃ r]
      have hηr : η < r := by rw [hη]; linarith [min_le_right δ₃ r]
      have hw : ∀ t, |t - t'| ≤ η → |t - t₀| < δ := by
        intro t ht
        have := abs_le.mp ht
        have hr1 := min_le_left (t' - (t₀ - δ)) ((t₀ + δ) - t')
        have hr2 := min_le_right (t' - (t₀ - δ)) ((t₀ + δ) - t')
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      refine ⟨s, t' - η, t' - η, t' + η, ?_, le_rfl, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [(hin (t' - η) (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))).2.2]
      · exact hΦ _ _ (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))
          (hw _ (by rw [show t' + η - t' = η by ring, abs_of_pos hηpos]))
      · intro t ht; exact absurd ht.2 (not_lt.mpr ht.1)
      · intro t ht
        have : |t - t'| ≤ η := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (hb3 (by rw [Real.dist_eq]; linarith)).le
      · exact (hin _ (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))).1.le
      · exact (hin _ (hw _ (by rw [show t' + η - t' = η by ring, abs_of_pos hηpos]))).1.le
      · exact (hin _ (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))).1
    · obtain ⟨δ₃, hδ₃, hb3⟩ := Metric.eventually_nhds_iff.mp (hc'.eventually (lt_mem_nhds hpos))
      set η := min δ₃ r / 2 with hη
      have hηpos : 0 < η := by positivity
      have hη3 : η < δ₃ := by rw [hη]; linarith [min_le_left δ₃ r]
      have hηr : η < r := by rw [hη]; linarith [min_le_right δ₃ r]
      have hw : ∀ t, |t - t'| ≤ η → |t - t₀| < δ := by
        intro t ht
        have := abs_le.mp ht
        have hr1 := min_le_left (t' - (t₀ - δ)) ((t₀ + δ) - t')
        have hr2 := min_le_right (t' - (t₀ - δ)) ((t₀ + δ) - t')
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      refine ⟨s, t' - η, t' + η, t' + η, ?_, by linarith, le_rfl, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [(hin (t' - η) (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))).2.2]
      · exact hΦ _ _ (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))
          (hw _ (by rw [show t' + η - t' = η by ring, abs_of_pos hηpos]))
      · intro t ht
        have : |t - t'| ≤ η := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (hb3 (by rw [Real.dist_eq]; linarith)).le
      · intro t ht; exact absurd ht.2 (not_le.mpr ht.1)
      · exact (hin _ (hw _ (by rw [show t' - η - t' = -η by ring, abs_neg, abs_of_pos hηpos]))).1.le
      · exact (hin _ (hw _ (by rw [show t' + η - t' = η by ring, abs_of_pos hηpos]))).1.le
      · exact (hin _ (hw _ (by rw [show t' + η - t' = η by ring, abs_of_pos hηpos]))).1
  · push_neg at hex
    have hw : ∀ t, |t - t₀| ≤ δ / 2 → |t - t₀| < δ := fun t ht => by linarith
    have hY0 : ∀ t, |t - t₀| ≤ δ / 2 → s * clockWD t = 0 := by
      intro t ht
      have := abs_le.mp ht
      rw [hex t ⟨by linarith, by linarith⟩, mul_zero]
    refine ⟨s, t₀ - δ / 2, t₀, t₀ + δ / 2, ?_, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, hg0⟩
    · linarith
    · exact hΦ _ _ (hw _ (by rw [show t₀ - δ / 2 - t₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]))
        (hw _ (by rw [show t₀ + δ / 2 - t₀ = δ / 2 by ring, abs_of_pos (by linarith)]))
    · intro t ht
      rw [hY0 t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    · intro t ht
      rw [hY0 t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    · exact (hin _ (hw _ (by rw [show t₀ - δ / 2 - t₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]))).1.le
    · exact (hin _ (hw _ (by rw [show t₀ + δ / 2 - t₀ = δ / 2 by ring, abs_of_pos (by linarith)]))).1.le

/-! ### The clock obstruction in "no crossing" form, and its non-vacuity -/

/-- **No short crossing without two touchdowns** (contrapositive of `short_crossing_two_touchdowns`): if the clock
turns by at most half a turn and `Z` has at most one zero inside, there is no vanishing integral. -/
theorem no_crossing_of_short {t₁ t₂ : ℝ} (h7 : 7 ≤ t₁) (h12 : t₁ < t₂) (hΦ : rsTheta t₂ - rsTheta t₁ ≤ π)
    (hone : ∀ γ₁ γ₂, t₁ < γ₁ → γ₁ < γ₂ → γ₂ < t₂ → hardyZ γ₁ = 0 → hardyZ γ₂ ≠ 0) :
    ∫ u in t₁..t₂, riemannZeta (1 / 2 + u * I) ≠ 0 := by
  intro hcross
  obtain ⟨γ₁, γ₂, h1, h2, h3, hz1, hz2⟩ := short_crossing_two_touchdowns h7 h12 hΦ hcross
  exact hone γ₁ γ₂ h1 h2 h3 hz1 hz2

/-- **The clock obstruction is not vacuous:** some window has a clock turn `≤ π` and no zero of `Z` at all. -/
theorem no_crossing_of_short_nonvacuous : ∃ t₁ t₂ : ℝ, 7 ≤ t₁ ∧ t₁ < t₂ ∧ rsTheta t₂ - rsTheta t₁ ≤ π ∧
    ∀ u ∈ Icc t₁ t₂, hardyZ u ≠ 0 := by
  obtain ⟨t₀, ht₀, hZ⟩ := exists_hardyZ_ne_zero
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.mp
    (continuous_hardyZ.continuousAt.eventually (isOpen_ne.mem_nhds hZ))
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.continuousAt_iff.mp (continuous_rsTheta.continuousAt (x := t₀)) (π / 2)
    (by linarith [Real.pi_pos])
  set δ := min (min δ₁ δ₂) 1 with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 := min_le_right _ _
  have hθ : ∀ t, |t - t₀| ≤ δ / 2 → |rsTheta t - rsTheta t₀| < π / 2 := by
    intro t ht
    have := hb2 (by rw [Real.dist_eq]; linarith : dist t t₀ < δ₂)
    rwa [Real.dist_eq] at this
  refine ⟨t₀ - δ / 2, t₀ + δ / 2, by linarith, by linarith, ?_, ?_⟩
  · have h1 := hθ (t₀ - δ / 2) (by rw [show t₀ - δ / 2 - t₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)])
    have h2 := hθ (t₀ + δ / 2) (by rw [show t₀ + δ / 2 - t₀ = δ / 2 by ring, abs_of_pos (by linarith)])
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  · intro u hu
    exact hb1 (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- **The common-cone law is not vacuous** (single-hump windows). -/
theorem common_cone_nonvacuous : ∃ (sp pk : ℕ → ℝ) (σ γ : ℝ), 7 ≤ sp 0 ∧
    (∀ j < 1, sp j < sp (j + 1)) ∧ (∀ j < 1, sp j ≤ pk j) ∧ (∀ j < 1, pk j ≤ sp (j + 1)) ∧
    (∀ j < 1, ∀ t ∈ Ico (sp j) (pk j), 0 ≤ (-1) ^ j * σ * clockWD t) ∧
    (∀ j < 1, ∀ t ∈ Ioc (pk j) (sp (j + 1)), (-1) ^ j * σ * clockWD t ≤ 0) ∧
    (∀ j < 1, 0 ≤ (-1) ^ j * σ * clockW (sp j)) ∧ (∀ j < 1, 0 ≤ (-1) ^ j * σ * clockW (sp (j + 1))) ∧
    (∀ j < 1, 0 < (-1) ^ j * σ * clockW (pk j)) ∧
    (∀ j < 1, (rsTheta (pk j) + rsTheta (sp (j + 1))) / 2 - π / 2 < γ + j * π) ∧
    (∀ j < 1, γ + j * π < (rsTheta (pk j) + rsTheta (sp j)) / 2 + π / 2) := by
  obtain ⟨s, t₁, tp, t₂, h7, h1, h2, h12, hΦ, hinc, hdec, hY1, hY2, hYp⟩ := clock_unimodal_nonvacuous
  refine ⟨fun j => if j = 0 then t₁ else t₂, fun _ => tp, s,
    ((rsTheta tp + rsTheta t₂) / 2 - π / 2 + ((rsTheta tp + rsTheta t₁) / 2 + π / 2)) / 2,
    by simpa using h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro j hj <;> obtain rfl : j = 0 := by omega
  all_goals simp only [one_ne_zero, ↓reduceIte, pow_zero, one_mul, zero_add, Nat.cast_zero,
    zero_mul, add_zero]
  · exact h12
  · exact h1
  · exact h2
  · exact hinc
  · exact hdec
  · exact hY1
  · exact hY2
  · exact hYp
  · linarith
  · linarith

end Generations
