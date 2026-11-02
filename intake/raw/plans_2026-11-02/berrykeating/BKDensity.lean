import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos

/-!
# Berry–Keating density = Weil archimedean kernel (2026-11-02)
Tom: "put a sonnet on 1, 2, and 3 please".

Item 3: the match between the archimedean kernel of the Weil form, `archKernel τ = Re ψ(¼ + iτ/2) − log π`
(`Definitions/Def_RH_Thesis_WeilForm.lean`, from Mathlib's `Complex.digamma`), and the Berry–Keating semiclassical density
`log(E/2π)/2π`. Mathlib has no Stirling for the digamma (`Stirling.lean` is factorials only; `Digamma.lean` has the
functional equation and `ψ(1)`, `ψ(½)`), so the asymptotic is proved here from the sealed digamma series
`RH.DigammaSeries.hasSum_digamma_of_re_pos` (`ψ(z) + γ = ∑ₘ ((m+1)⁻¹ − (z+m)⁻¹)`, `Re z > 0`) by a sum-versus-logarithm
comparison, Mathlib only plus that one sealed theorem:

* `midpoint_bound`: for `x ≥ ¼`, `|x/(x²+y²) − ½(log((x+½)²+y²) − log((x−½)²+y²))| ≤ 2/((x−½)²+y²)`
  (log sandwiched between `1 − 1/u` and `u − 1`);
* `partial_sum_bound`: the midpoint logs telescope, so `∑_{m<M} (m+¼)/((m+¼)²+y²)` is `½(G(M−¼) − G(−¼))` up to
  `tailB y = ∑ₘ 2/((m−¼)²+y²)`; `tendsto_tailB`: `tailB y → 0` (dominated convergence, majorant `8/(m+1)²`);
* `hasSum_re_digamma`, `tendsto_harm_sub`: the real part of the series; `H_M − ½ log((M−¼)²+y²) → γ`;
* `re_digamma_sub_half_log_le`: for `y ≥ 1`, `|Re ψ(¼+iy) − ½ log(y² + 1/16)| ≤ tailB y`;
* `re_digamma_sub_log_le`, `tendsto_re_digamma_sub_log`: `|Re ψ(¼+iy) − log y| ≤ tailB y + 1/(32y²)` and
  `Re ψ(¼+iy) − log y → 0`, the Stirling asymptotic of the digamma on the line `Re z = ¼`;
* `archKernel_sub_log_le`, `archKernel_sub_log_tendsto`: `archKernel τ − log(τ/2π) → 0` as `τ → +∞`, with the explicit
  error bound for `τ ≥ 2` (the limit constant is exactly `0`: `Re ψ(¼+iτ/2) = log(τ/2) + o(1)` and `log(τ/2) − log π = log(τ/2π)`);
* `archKernel_div_sub_bk_tendsto`, `hasDerivAt_bkCount`, `archKernel_div_sub_deriv_bkCount_tendsto`:
  `archKernel τ/2π − log(τ/2π)/2π → 0`, i.e. `archKernel τ/2π − (d/dE)[(E/2π)(log(E/2π) − 1) + 1]_{E=τ} → 0`
  (`bk_density` of `BerryKeating.lean`, copied; with `archKernel = 2θ′` of `counting/Counting.lean` this is `θ′(τ)/π ~ BK density`).

Not here: a rate (`tailB y = O(1/y)` is true and not proved; the sealed `density_digamma_tail_bound` is the same kind of
estimate); the comparison with `N(T)` itself (θ(T)/π + 1 vs the BK count: integrate this limit, not done); the Berry–Keating
boundary condition.
-/

namespace RH.Plans.BerryKeating.Density

open Filter Topology

/-- Midpoint comparison: for `x ≥ 1/4`, `y > 0`,
`|x/(x²+y²) − ½(log((x+½)²+y²) − log((x−½)²+y²))| ≤ 2/((x−½)²+y²)`. -/
lemma midpoint_bound {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 0 < y) :
    |x / (x ^ 2 + y ^ 2) - (Real.log ((x + 1 / 2) ^ 2 + y ^ 2) - Real.log ((x - 1 / 2) ^ 2 + y ^ 2)) / 2|
      ≤ 2 / ((x - 1 / 2) ^ 2 + y ^ 2) := by
  have hxpos : 0 < x := by linarith
  set A := (x - 1 / 2) ^ 2 + y ^ 2 with hA
  set B := (x + 1 / 2) ^ 2 + y ^ 2 with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hBA : B = A + 2 * x := by rw [hA, hB]; ring
  have hAf : A ≤ x ^ 2 + y ^ 2 := by rw [hA]; nlinarith
  have hfB : x ^ 2 + y ^ 2 ≤ B := by rw [hB]; nlinarith
  have hl1 : Real.log B - Real.log A ≤ 2 * x / A := by
    rw [← Real.log_div hBpos.ne' hApos.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hBpos hApos)
    have e : B / A - 1 = 2 * x / A := by rw [hBA]; field_simp; ring
    linarith
  have hl2 : 2 * x / B ≤ Real.log B - Real.log A := by
    rw [← Real.log_div hBpos.ne' hApos.ne']
    have := Real.one_sub_inv_le_log_of_pos (div_pos hBpos hApos)
    have e : 1 - (B / A)⁻¹ = 2 * x / B := by rw [inv_div, hBA]; field_simp; ring
    linarith
  have hf1 : x / B ≤ x / (x ^ 2 + y ^ 2) := div_le_div_of_nonneg_left hxpos.le (by positivity) hfB
  have hf2 : x / (x ^ 2 + y ^ 2) ≤ x / A := div_le_div_of_nonneg_left hxpos.le hApos hAf
  have h3 : x / A - x / B = 2 * x ^ 2 / (A * B) := by
    rw [hBA]; field_simp; ring
  have h4 : 2 * x ^ 2 / (A * B) ≤ 2 / A := by
    rw [div_le_div_iff₀ (by positivity) hApos]
    have : x ^ 2 ≤ B := by rw [hB]; nlinarith
    nlinarith
  have e1 : 2 * x / B / 2 = x / B := by ring
  have e2 : 2 * x / A / 2 = x / A := by ring
  rw [abs_sub_le_iff]
  constructor <;> linarith


/-- `∑ 1/(n+1)²` converges. -/
lemma summable_inv_sq_succ : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  simpa using this

/-- The tail error `∑ₘ 2/((m − ¼)² + y²)`. -/
noncomputable def tailB (y : ℝ) : ℝ := ∑' m : ℕ, 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2)

/-- Uniform majorant `8/(m+1)²` of the tail terms for `y ≥ 1`. -/
lemma tailB_term_le (m : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2) ≤ 8 * (1 / ((m : ℝ) + 1) ^ 2) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ((m : ℝ) + 1) ^ 2 / 4 ≤ ((m : ℝ) - 1 / 4) ^ 2 + y ^ 2 := by
    have : 1 ≤ y ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((m : ℝ) - 2 / 3)]
  calc 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2) ≤ 2 / (((m : ℝ) + 1) ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    _ = 8 * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp; norm_num

/-- The tail terms are summable for `y ≥ 1`. -/
lemma summable_tailB_term {y : ℝ} (hy : 1 ≤ y) :
    Summable fun m : ℕ => 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2) :=
  Summable.of_nonneg_of_le (fun m => by positivity) (fun m => tailB_term_le m hy)
    (summable_inv_sq_succ.mul_left 8)

/-- The tail error tends to `0` as `y → ∞` (dominated convergence). -/
lemma tendsto_tailB : Tendsto tailB atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (f := fun (y : ℝ) (m : ℕ) => 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2)) (g := fun _ => (0 : ℝ))
    (bound := fun m : ℕ => 8 * (1 / ((m : ℝ) + 1) ^ 2)) (summable_inv_sq_succ.mul_left 8)
    (fun m => tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)))
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy m
      rw [Real.norm_of_nonneg (by positivity)]
      exact tailB_term_le m hy)
  rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) by simp]
  exact h


/-- `G(x) = log(x² + y²)`; `½ G` is the antiderivative of `x/(x²+y²)`. -/
noncomputable def Gl (y x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2)

/-- **Sum versus telescoping logarithm.** For `y ≥ 1`,
`|∑_{m<M} (m+¼)/((m+¼)²+y²) − ½(G(M−¼) − G(−¼))| ≤ ∑ₘ 2/((m−¼)²+y²)`. -/
lemma partial_sum_bound {y : ℝ} (hy : 1 ≤ y) (M : ℕ) :
    |∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
        - (Gl y ((M : ℝ) - 1 / 4) - Gl y (-(1 / 4))) / 2| ≤ tailB y := by
  have hy0 : 0 < y := by linarith
  have htel : ∑ m ∈ Finset.range M, (Gl y ((m : ℝ) + 1 / 4 + 1 / 2) - Gl y ((m : ℝ) + 1 / 4 - 1 / 2))
      = Gl y ((M : ℝ) - 1 / 4) - Gl y (-(1 / 4)) := by
    have h := Finset.sum_range_sub (fun m : ℕ => Gl y ((m : ℝ) + 1 / 4 - 1 / 2)) M
    have e1 : Gl y ((M : ℝ) - 1 / 4) = Gl y (((M : ℕ) : ℝ) + 1 / 4 - 1 / 2) := by congr 1; ring
    have e2 : Gl y (-(1 / 4)) = Gl y (((0 : ℕ) : ℝ) + 1 / 4 - 1 / 2) := by congr 1; push_cast; ring
    rw [e1, e2, ← h]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e3 : Gl y ((m : ℝ) + 1 / 4 + 1 / 2) = Gl y (((m + 1 : ℕ) : ℝ) + 1 / 4 - 1 / 2) := by
      congr 1; push_cast; ring
    show _ = Gl y (((m + 1 : ℕ) : ℝ) + 1 / 4 - 1 / 2) - Gl y ((m : ℝ) + 1 / 4 - 1 / 2)
    rw [e3]
  have hdiff : ∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
        - (Gl y ((M : ℝ) - 1 / 4) - Gl y (-(1 / 4))) / 2
      = ∑ m ∈ Finset.range M, ((((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
        - (Gl y ((m : ℝ) + 1 / 4 + 1 / 2) - Gl y ((m : ℝ) + 1 / 4 - 1 / 2)) / 2) := by
    symm
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, htel]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun m _ => ?_)
    (g := fun m : ℕ => 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2))) ?_
  · have := midpoint_bound (x := (m : ℝ) + 1 / 4) (y := y) (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) hy0
    simp only [Gl]
    refine this.trans (le_of_eq ?_)
    rw [show (m : ℝ) + 1 / 4 - 1 / 2 = m - 1 / 4 by ring]
  · exact (summable_tailB_term hy).sum_le_tsum _ (fun m _ => by positivity)


/-- The real part of the sealed digamma series at `¼ + iy`: `∑ₘ [1/(m+1) − (m+¼)/((m+¼)²+y²)] = Re ψ(¼+iy) + γ`. -/
lemma hasSum_re_digamma (y : ℝ) :
    HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
      ((Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re + Real.eulerMascheroniConstant) := by
  have h := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := 1 / 4 + (y : ℂ) * Complex.I) (by simp)
  have h2 := ((Complex.hasSum_iff _ _).1 h).1
  convert h2 using 1
  · funext m
    simp only [Complex.sub_re, Complex.inv_re, Complex.normSq_apply]
    simp
    ring
  · simp

/-- `H_N` as a real sum. -/
lemma harmonic_real (N : ℕ) : ((harmonic N : ℚ) : ℝ) = ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) := by
  simp [harmonic]

/-- `H_M − ½ log((M−¼)² + y²) → γ`. -/
lemma tendsto_harm_sub (y : ℝ) :
    Tendsto (fun M : ℕ => ((harmonic M : ℚ) : ℝ) - Gl y ((M : ℝ) - 1 / 4) / 2) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h1 : Tendsto (fun M : ℕ => Gl y ((M : ℝ) - 1 / 4) / 2 - Real.log M) atTop (𝓝 0) := by
    have hq : Tendsto (fun M : ℕ => (1 - (1 / 4) * (1 / (M : ℝ))) ^ 2 + y ^ 2 * (1 / (M : ℝ)) ^ 2) atTop
        (𝓝 1) := by
      have h0 : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul (1 / 4))).pow 2
        |>.add ((h0.pow 2).const_mul (y ^ 2))
      simpa using this
    have hl := (hq.log (by norm_num)).const_mul (1 / 2)
    simp only [Real.log_one, mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := by positivity
    have e : (1 - (1 / 4) * (1 / (M : ℝ))) ^ 2 + y ^ 2 * (1 / (M : ℝ)) ^ 2
        = (((M : ℝ) - 1 / 4) ^ 2 + y ^ 2) / (M : ℝ) ^ 2 := by field_simp
    have hpos : 0 < ((M : ℝ) - 1 / 4) ^ 2 + y ^ 2 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      nlinarith [sq_nonneg y]
    rw [e, Real.log_div hpos.ne' (by positivity), Real.log_pow]
    simp only [Gl]
    push_cast
    ring
  have := Real.tendsto_harmonic_sub_log.sub h1
  simpa [sub_sub_sub_cancel_right] using this

/-- **Series-side estimate.** For `y ≥ 1`,
`|Re ψ(¼ + iy) − ½ log(y² + 1/16)| ≤ ∑ₘ 2/((m − ¼)² + y²)`. -/
theorem re_digamma_sub_half_log_le {y : ℝ} (hy : 1 ≤ y) :
    |(Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log (y ^ 2 + 1 / 16) / 2| ≤ tailB y := by
  have hS := (hasSum_re_digamma y).tendsto_sum_nat
  set R := (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re + Real.eulerMascheroniConstant with hR
  have hseq : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      (1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
      = ((harmonic M : ℚ) : ℝ) - ∑ m ∈ Finset.range M, (((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := by
    intro M; rw [Finset.sum_sub_distrib, harmonic_real]
  have hlim : Tendsto (fun M : ℕ => |∑ m ∈ Finset.range M,
      (1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
      - (((harmonic M : ℚ) : ℝ) - Gl y ((M : ℝ) - 1 / 4) / 2 + Gl y (-(1 / 4)) / 2)|) atTop
      (𝓝 |R - (Real.eulerMascheroniConstant + Gl y (-(1 / 4)) / 2)|) :=
    (hS.sub ((tendsto_harm_sub y).add_const _)).abs
  have hle : ∀ M : ℕ, |∑ m ∈ Finset.range M,
      (1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + y ^ 2))
      - (((harmonic M : ℚ) : ℝ) - Gl y ((M : ℝ) - 1 / 4) / 2 + Gl y (-(1 / 4)) / 2)| ≤ tailB y := by
    intro M
    have := partial_sum_bound hy M
    rw [hseq M]
    refine le_trans (le_of_eq ?_) this
    rw [← abs_neg]
    congr 1
    ring
  have h := le_of_tendsto' hlim hle
  have hG : Gl y (-(1 / 4)) = Real.log (y ^ 2 + 1 / 16) := by
    simp only [Gl]; congr 1; ring
  rw [hG, hR] at h
  have e : (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re + Real.eulerMascheroniConstant
      - (Real.eulerMascheroniConstant + Real.log (y ^ 2 + 1 / 16) / 2)
      = (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log (y ^ 2 + 1 / 16) / 2 := by ring
  rwa [e] at h


/-- `0 ≤ ½ log(y² + 1/16) − log y ≤ 1/(32 y²)`. -/
lemma half_log_sub_log_bounds {y : ℝ} (hy : 0 < y) :
    0 ≤ Real.log (y ^ 2 + 1 / 16) / 2 - Real.log y ∧
      Real.log (y ^ 2 + 1 / 16) / 2 - Real.log y ≤ 1 / (32 * y ^ 2) := by
  have hy2 : 0 < y ^ 2 := by positivity
  have hlog2 : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hQ : Real.log (y ^ 2 + 1 / 16) - Real.log (y ^ 2) = Real.log ((y ^ 2 + 1 / 16) / y ^ 2) :=
    (Real.log_div (by positivity) hy2.ne').symm
  have h1 : 0 ≤ Real.log ((y ^ 2 + 1 / 16) / y ^ 2) :=
    Real.log_nonneg (by rw [le_div_iff₀ hy2]; linarith)
  have h2 : Real.log ((y ^ 2 + 1 / 16) / y ^ 2) ≤ 1 / (16 * y ^ 2) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (y ^ 2 + 1 / 16) / y ^ 2 by positivity)
    have e : (y ^ 2 + 1 / 16) / y ^ 2 - 1 = 1 / (16 * y ^ 2) := by field_simp; ring
    linarith
  rw [hlog2] at hQ
  have e2 : 1 / (32 * y ^ 2) = 1 / (16 * y ^ 2) / 2 := by field_simp; ring
  constructor <;> linarith


/-- **Quantitative form.** For `y ≥ 1`, `|Re ψ(¼ + iy) − log y| ≤ ∑ₘ 2/((m−¼)² + y²) + 1/(32 y²)`. -/
theorem re_digamma_sub_log_le {y : ℝ} (hy : 1 ≤ y) :
    |(Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y| ≤ tailB y + 1 / (32 * y ^ 2) := by
  have h1 := re_digamma_sub_half_log_le hy
  have h2 := half_log_sub_log_bounds (show 0 < y by linarith)
  have e : (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y
      = ((Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log (y ^ 2 + 1 / 16) / 2)
        + (Real.log (y ^ 2 + 1 / 16) / 2 - Real.log y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h2.1]
  linarith [h2.2]

/-- **Stirling for the digamma on the line `Re z = ¼`:** `Re ψ(¼ + iy) − log y → 0` as `y → +∞`. -/
theorem tendsto_re_digamma_sub_log :
    Tendsto (fun y : ℝ => (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y) atTop (𝓝 0) := by
  have hb : Tendsto (fun y : ℝ => tailB y + 1 / (32 * y ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => 1 / (32 * y ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero))
    simpa using tendsto_tailB.add h2
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  rw [Real.norm_eq_abs]
  exact re_digamma_sub_log_le hy

/-- **The Weil archimedean kernel is the Berry–Keating log:** `archKernel τ − log(τ/2π) → 0` as `τ → +∞`
(`archKernel τ = Re ψ(¼ + iτ/2) − log π`). -/
theorem archKernel_sub_log_tendsto :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))) atTop (𝓝 0) := by
  have hy : Tendsto (fun τ : ℝ => τ / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  refine (tendsto_re_digamma_sub_log.comp hy).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  simp only [Function.comp_apply, RH.Thesis.archKernel]
  have e : (1 / 4 + (((τ / 2 : ℝ)) : ℂ) * Complex.I) = 1 / 4 + (τ : ℂ) / 2 * Complex.I := by push_cast; ring
  rw [e]
  have : Real.log (τ / (2 * Real.pi)) = Real.log (τ / 2) - Real.log Real.pi := by
    rw [← Real.log_div (by positivity) Real.pi_pos.ne']; congr 1; field_simp
  rw [this]; ring


/-- **Explicit error.** For `τ ≥ 2`, `|archKernel τ − log(τ/2π)| ≤ ∑ₘ 2/((m−¼)² + (τ/2)²) + 1/(32 (τ/2)²)`. -/
theorem archKernel_sub_log_le {τ : ℝ} (hτ : 2 ≤ τ) :
    |RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))| ≤ tailB (τ / 2) + 1 / (32 * (τ / 2) ^ 2) := by
  have h := re_digamma_sub_log_le (y := τ / 2) (by linarith)
  have hτ0 : 0 < τ := by linarith
  have e : (1 / 4 + (((τ / 2 : ℝ)) : ℂ) * Complex.I) = 1 / 4 + (τ : ℂ) / 2 * Complex.I := by push_cast; ring
  rw [e] at h
  have : Real.log (τ / (2 * Real.pi)) = Real.log (τ / 2) - Real.log Real.pi := by
    rw [← Real.log_div (by positivity) Real.pi_pos.ne']; congr 1; field_simp
  simp only [RH.Thesis.archKernel]
  rw [this]
  convert h using 2
  ring

/-- **The match with the Berry–Keating density, normalised:** `archKernel τ/2π − log(τ/2π)/2π → 0`. -/
theorem archKernel_div_sub_bk_tendsto :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ / (2 * Real.pi) - Real.log (τ / (2 * Real.pi)) / (2 * Real.pi))
      atTop (𝓝 0) := by
  have := archKernel_sub_log_tendsto.div_const (2 * Real.pi)
  simpa [sub_div] using this

/-- The Berry–Keating state count `(E/2π)(log(E/2π) − 1) + 1` (as in `BerryKeating.lean`). -/
noncomputable def bkCount (E : ℝ) : ℝ := E / (2 * Real.pi) * (Real.log (E / (2 * Real.pi)) - 1) + 1

/-- The Berry–Keating density of states `log(E/2π)/2π` (copy of `bk_density`). -/
theorem hasDerivAt_bkCount {E : ℝ} (hE : 0 < E) :
    HasDerivAt bkCount (Real.log (E / (2 * Real.pi)) / (2 * Real.pi)) E := by
  have hE' : E / (2 * Real.pi) ≠ 0 := by positivity
  have h := (((hasDerivAt_id E).div_const (2 * Real.pi)).mul
    ((((hasDerivAt_id E).div_const (2 * Real.pi)).log hE').sub_const 1)).add_const 1
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Weil archimedean kernel against the Berry–Keating semiclassical density:**
`archKernel τ/2π − (d/dE)[(E/2π)(log(E/2π) − 1) + 1]_{E = τ} → 0` as `τ → +∞`. -/
theorem archKernel_div_sub_deriv_bkCount_tendsto :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ / (2 * Real.pi) - deriv bkCount τ) atTop (𝓝 0) := by
  refine archKernel_div_sub_bk_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [(hasDerivAt_bkCount hτ).deriv]

end RH.Plans.BerryKeating.Density
