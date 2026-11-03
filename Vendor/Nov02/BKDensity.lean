-- VENDORED from intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean@0226a145 (whole file except the chunks of the pasted duplicates (config spans); commit 0226a145, the archimedean kernel against the Berry-Keating density): the module laid out at Gate A as Plans.Nov02.BKDensity, minus the
-- declarations frozen in ['Def_RH_BerryKeating_Density'], namespaces {'RH.Plans.BerryKeating': 'RH.BerryKeating', 'RH.Plans.LaxMilgram': 'RH.LaxMilgram', 'RH.Plans.LPMargin': 'RH.LPMargin'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit30. Do not edit; regenerate.
import Vendor.Nov02.ArchLogSharp
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Definitions.Def_RH_BerryKeating_Density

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
* `re_digamma_sub_half_log_le_vendored`: for `y ≥ 1`, `|Re ψ(¼+iy) − ½ log(y² + 1/16)| ≤ tailB y`;
* `re_digamma_sub_log_le_vendored`, `tendsto_re_digamma_sub_log_vendored`: `|Re ψ(¼+iy) − log y| ≤ tailB y + 1/(32y²)` and
  `Re ψ(¼+iy) − log y → 0`, the Stirling asymptotic of the digamma on the line `Re z = ¼`;
* `archKernel_sub_log_le_vendored`, `archKernel_sub_log_tendsto_vendored`: `archKernel τ − log(τ/2π) → 0` as `τ → +∞`, with the explicit
  error bound for `τ ≥ 2` (the limit constant is exactly `0`: `Re ψ(¼+iτ/2) = log(τ/2) + o(1)` and `log(τ/2) − log π = log(τ/2π)`);
* `archKernel_div_sub_bk_tendsto_vendored`, `hasDerivAt_bkCount`, `archKernel_div_sub_deriv_bkCount_tendsto_vendored`:
  `archKernel τ/2π − log(τ/2π)/2π → 0`, i.e. `archKernel τ/2π − (d/dE)[(E/2π)(log(E/2π) − 1) + 1]_{E=τ} → 0`
  (`bk_density_vendored` of `BerryKeating.lean`, copied; with `archKernel = 2θ′` of `counting/Counting.lean` this is `θ′(τ)/π ~ BK density`).

Not here: a rate (`tailB y = O(1/y)` is true and not proved; the sealed `density_digamma_tail_bound` is the same kind of
estimate); the comparison with `N(T)` itself (θ(T)/π + 1 vs the BK count: integrate this limit, not done); the Berry–Keating
boundary condition.
-/

namespace RH.BerryKeating.Density
open RH.Plans.DigammaFix.ArchLogSharp

open Filter Topology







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








/-- **Series-side estimate.** For `y ≥ 1`,
`|Re ψ(¼ + iy) − ½ log(y² + 1/16)| ≤ ∑ₘ 2/((m − ¼)² + y²)`. -/
theorem re_digamma_sub_half_log_le_vendored {y : ℝ} (hy : 1 ≤ y) :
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




/-- **Quantitative form.** For `y ≥ 1`, `|Re ψ(¼ + iy) − log y| ≤ ∑ₘ 2/((m−¼)² + y²) + 1/(32 y²)`. -/
theorem re_digamma_sub_log_le_vendored {y : ℝ} (hy : 1 ≤ y) :
    |(Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y| ≤ tailB y + 1 / (32 * y ^ 2) := by
  have h1 := re_digamma_sub_half_log_le_vendored hy
  have h2 := half_log_sub_log_bounds (show 0 < y by linarith)
  have e : (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y
      = ((Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log (y ^ 2 + 1 / 16) / 2)
        + (Real.log (y ^ 2 + 1 / 16) / 2 - Real.log y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h2.1]
  linarith [h2.2]

/-- **Stirling for the digamma on the line `Re z = ¼`:** `Re ψ(¼ + iy) − log y → 0` as `y → +∞`. -/
theorem tendsto_re_digamma_sub_log_vendored :
    Tendsto (fun y : ℝ => (Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y) atTop (𝓝 0) := by
  have hb : Tendsto (fun y : ℝ => tailB y + 1 / (32 * y ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => 1 / (32 * y ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero))
    simpa using tendsto_tailB.add h2
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  rw [Real.norm_eq_abs]
  exact re_digamma_sub_log_le_vendored hy

/-- **The Weil archimedean kernel is the Berry–Keating log:** `archKernel τ − log(τ/2π) → 0` as `τ → +∞`
(`archKernel τ = Re ψ(¼ + iτ/2) − log π`). -/
theorem archKernel_sub_log_tendsto_vendored :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))) atTop (𝓝 0) := by
  have hy : Tendsto (fun τ : ℝ => τ / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  refine (tendsto_re_digamma_sub_log_vendored.comp hy).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  simp only [Function.comp_apply, RH.Thesis.archKernel]
  have e : (1 / 4 + (((τ / 2 : ℝ)) : ℂ) * Complex.I) = 1 / 4 + (τ : ℂ) / 2 * Complex.I := by push_cast; ring
  rw [e]
  have : Real.log (τ / (2 * Real.pi)) = Real.log (τ / 2) - Real.log Real.pi := by
    rw [← Real.log_div (by positivity) Real.pi_pos.ne']; congr 1; field_simp
  rw [this]; ring


/-- **Explicit error.** For `τ ≥ 2`, `|archKernel τ − log(τ/2π)| ≤ ∑ₘ 2/((m−¼)² + (τ/2)²) + 1/(32 (τ/2)²)`. -/
theorem archKernel_sub_log_le_vendored {τ : ℝ} (hτ : 2 ≤ τ) :
    |RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))| ≤ tailB (τ / 2) + 1 / (32 * (τ / 2) ^ 2) := by
  have h := re_digamma_sub_log_le_vendored (y := τ / 2) (by linarith)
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
theorem archKernel_div_sub_bk_tendsto_vendored :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ / (2 * Real.pi) - Real.log (τ / (2 * Real.pi)) / (2 * Real.pi))
      atTop (𝓝 0) := by
  have := archKernel_sub_log_tendsto_vendored.div_const (2 * Real.pi)
  simpa [sub_div] using this




/-- The Berry–Keating density of states `log(E/2π)/2π` (copy of `bk_density_vendored`). -/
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
theorem archKernel_div_sub_deriv_bkCount_tendsto_vendored :
    Tendsto (fun τ : ℝ => RH.Thesis.archKernel τ / (2 * Real.pi) - deriv bkCount τ) atTop (𝓝 0) := by
  refine archKernel_div_sub_bk_tendsto_vendored.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [(hasDerivAt_bkCount hτ).deriv]

end RH.BerryKeating.Density
