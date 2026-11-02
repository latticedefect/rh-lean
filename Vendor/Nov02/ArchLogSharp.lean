-- VENDORED from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e): the module laid out at Gate A as Plans.Nov02.ArchLogSharp, minus the
-- declarations frozen in ['Def_RH_Plans_DigammaFix_ArchLogSharp'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit27. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Definitions.Def_RH_Plans_DigammaFix_ArchLogSharp

/-!
# The coefficient-1 growth of the archimedean kernel, with an explicit rate (2026-11-02)

Tom: "so do you deploy a sonnet to fix all of them" (the digamma bypasses of `digamma_harmonics/MAP.md`; this is item B3, the factor 1/2
lost in `archKernel_ge_log` of `plans_2026-11-01/bet/Bet.lean`, `k(τ) >= -5.39 + (1/2) log(τ/2)`, "we lose a factor 2 in the exponent").

Intake file, not built; checked with the lean-lsp tools only. Imports `Definitions.Def_RH_Thesis_WeilForm` and the sealed series
`Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos` only.

## Source

The Stirling comparison (`midpoint_bound` .. `re_digamma_sub_log_le`, `archKernel_sub_log_le`) is COPIED from
`intake/raw/plans_2026-11-02/berrykeating/BKDensity.lean` (same session, same author line), with namespace changed; intake files are not
importable. NEW here: `tailB_le_vendored` (the rate), and everything from `archKernel_ge_log_sharp_vendored` on.

## What is proved (axioms: `propext`, `Classical.choice`, `Quot.sound` only)

* `tailB_le_vendored : 1 <= y -> tailB y <= 4/(y - 3/4)`. The rate that `BKDensity.lean` left open ("`tailB = O(1/y)` is true and not proved").
  Proof: `2/((m-1/4)^2+y^2) <= 4 (1/(m+y-3/4) - 1/(m+y+1/4))` (because `(a+y)^2 <= 2(a^2+y^2)`), telescoped.
* `abs_archKernel_sub_log_le_vendored : 3 <= tau -> |archKernel tau - log(tau/2pi)| <= 17/tau`.
* `archKernel_ge_log_sharp_vendored : 3 <= tau -> log(tau/2pi) - 17/tau <= archKernel tau`. This is the coefficient-1 lower bound: it replaces
  `archKernel_ge_log` (`-5.39 + (1/2) log(tau/2)`, valid for all `tau > 0`). Unlike the old bound it is only for `tau >= 3`; for
  `0 < tau < 3` the old floor `-5.39 < k` (sealed `archKernel_zero_gt2` + `archKernel_ge_partial`) is still the tool.
* `uv_dominance_sharp_vendored : 0 <= S -> |P| <= S -> 2*pi*exp(1+2S) <= tau -> 2*P <= archKernel tau`, the sharp S1 UV-dominance.

## Downstream consequence (the identifiable consumer)

The consumer is `Bet.lean`'s `Tcut x = 2 exp(10.78 + 4 S(x))` and `S1_uv_dominance` (`tau >= Tcut x => 2 P_x(tau) <= k(tau)`, where
`|P_x(tau)| <= S(x) = sum_{n<=x} Lambda(n)/sqrt n`, `abs_primeSym_le`). With `uv_dominance_sharp_vendored` the cut becomes

    Tcut'(x) = 2 pi exp(1 + 2 S(x))        (instead of 2 exp(10.78 + 4 S(x))).

The exponent coefficient of `S(x)` drops from 4 to 2: with `S(x) ~ 2 sqrt x` this is `log T ~ 4 sqrt x`, exactly Tom's `e^{4 sqrt x}`
(the old cut gave `8 sqrt x`). Examples (the same `S(x)` values as `BET_NOTES.md`, outside-Lean numbers): `x = 2`: `T` from `7e5`
(`10^5.8`) to about `46`; `x = 10^4`: `log10 T` from `348` to about `173`. Also with `S = 0`: `k(tau) >= 0` for `tau >= 2 pi e` (about 17.08),
against the old cut near `5e4`. NOT done here: re-proving `Bet.lean` against `Tcut'` (intake files are not importable; this file proves the
one inequality the swap needs).
-/

namespace RH.Plans.DigammaFix.ArchLogSharp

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


/-! ## NEW: the rate for `tailB` -/

/-- One telescoping step: `2/((m-1/4)^2+y^2) <= 4 (1/(m+y-3/4) - 1/(m+y+1/4))` for `y >= 1`. -/
lemma tailB_term_le_telescope (m : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2)
      ≤ 4 * (1 / ((m : ℝ) + y - 3 / 4) - 1 / (((m + 1 : ℕ) : ℝ) + y - 3 / 4)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 0 < (m : ℝ) + y - 3 / 4 := by linarith
  have h2 : 0 < (m : ℝ) + y + 1 / 4 := by linarith
  have e : 1 / ((m : ℝ) + y - 3 / 4) - 1 / (((m + 1 : ℕ) : ℝ) + y - 3 / 4)
      = 1 / (((m : ℝ) + y - 3 / 4) * ((m : ℝ) + y + 1 / 4)) := by
    rw [show ((m + 1 : ℕ) : ℝ) + y - 3 / 4 = (m : ℝ) + y + 1 / 4 by push_cast; ring,
      div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    ring
  rw [e, show 4 * (1 / (((m : ℝ) + y - 3 / 4) * ((m : ℝ) + y + 1 / 4)))
      = 4 / (((m : ℝ) + y - 3 / 4) * ((m : ℝ) + y + 1 / 4)) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((m : ℝ) - 1 / 4 - y)]

/-- **The rate.** For `y >= 1`, `tailB y <= 4/(y - 3/4)`. -/
theorem tailB_le_vendored {y : ℝ} (hy : 1 ≤ y) : tailB y ≤ 4 / (y - 3 / 4) := by
  have hy' : 0 < y - 3 / 4 := by linarith
  unfold tailB
  refine Real.tsum_le_of_sum_range_le (fun m => by positivity) (fun M => ?_)
  have hsum : ∑ m ∈ Finset.range M, 4 * (1 / ((m : ℝ) + y - 3 / 4) - 1 / (((m + 1 : ℕ) : ℝ) + y - 3 / 4))
      = 4 * (1 / ((0 : ℕ) + y - 3 / 4) - 1 / (((M : ℕ) : ℝ) + y - 3 / 4)) := by
    rw [← Finset.mul_sum]
    congr 1
    have := Finset.sum_range_sub' (fun m : ℕ => 1 / ((m : ℝ) + y - 3 / 4)) M
    simpa using this
  calc ∑ m ∈ Finset.range M, 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2)
      ≤ ∑ m ∈ Finset.range M, 4 * (1 / ((m : ℝ) + y - 3 / 4) - 1 / (((m + 1 : ℕ) : ℝ) + y - 3 / 4)) :=
        Finset.sum_le_sum fun m _ => tailB_term_le_telescope m hy
    _ = 4 * (1 / ((0 : ℕ) + y - 3 / 4) - 1 / (((M : ℕ) : ℝ) + y - 3 / 4)) := hsum
    _ ≤ 4 / (y - 3 / 4) := by
        have h0 : (0 : ℝ) ≤ 1 / (((M : ℕ) : ℝ) + y - 3 / 4) := by
          have : 0 < ((M : ℕ) : ℝ) + y - 3 / 4 := by
            have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
            linarith
          positivity
        have : 4 * (1 / (((0 : ℕ) : ℝ) + y - 3 / 4)) = 4 / (y - 3 / 4) := by
          rw [Nat.cast_zero, zero_add]; ring
        nlinarith

/-- `Re ψ(1/4 + iy)` against `log y` with the explicit rate, `y >= 1`. -/
theorem abs_re_digamma_sub_log_le_rate {y : ℝ} (hy : 1 ≤ y) :
    |(Complex.digamma (1 / 4 + (y : ℂ) * Complex.I)).re - Real.log y|
      ≤ 4 / (y - 3 / 4) + 1 / (32 * y ^ 2) :=
  (re_digamma_sub_log_le hy).trans (by linarith [tailB_le_vendored hy])

/-- **Explicit two-sided rate.** For `tau >= 3`, `|archKernel tau - log(tau/2pi)| <= 17/tau`. -/
theorem abs_archKernel_sub_log_le_vendored {τ : ℝ} (hτ : 3 ≤ τ) :
    |RH.Thesis.archKernel τ - Real.log (τ / (2 * Real.pi))| ≤ 17 / τ := by
  have h := archKernel_sub_log_le (by linarith : (2 : ℝ) ≤ τ)
  have hτ0 : 0 < τ := by linarith
  refine h.trans ?_
  have h1 : tailB (τ / 2) ≤ 16 / τ := by
    refine (tailB_le_vendored (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hτ0]
    nlinarith
  have h2 : 1 / (32 * (τ / 2) ^ 2) ≤ 1 / τ := by
    rw [div_le_div_iff₀ (by positivity) hτ0]
    nlinarith
  have e : 17 / τ = 16 / τ + 1 / τ := by ring
  linarith

/-- **The coefficient-1 lower bound** (replaces `archKernel_ge_log`, whose exponent is `1/2`):
`log(tau/2pi) - 17/tau <= archKernel tau` for `tau >= 3`. -/
theorem archKernel_ge_log_sharp_vendored {τ : ℝ} (hτ : 3 ≤ τ) :
    Real.log (τ / (2 * Real.pi)) - 17 / τ ≤ RH.Thesis.archKernel τ := by
  have := (abs_le.mp (abs_archKernel_sub_log_le_vendored hτ)).1
  linarith

/-- The matching upper bound `archKernel tau <= log(tau/2pi) + 17/tau` for `tau >= 3`. -/
theorem archKernel_le_log_sharp_vendored {τ : ℝ} (hτ : 3 ≤ τ) :
    RH.Thesis.archKernel τ ≤ Real.log (τ / (2 * Real.pi)) + 17 / τ := by
  have := (abs_le.mp (abs_archKernel_sub_log_le_vendored hτ)).2
  linarith

/-- **Sharp UV dominance** (the swap for `Bet.lean`'s `S1_uv_dominance`): if `|P| <= S` then
`tau >= 2 pi exp(1 + 2S)` forces `2P <= archKernel tau`. The old cut was `2 exp(10.78 + 4S)`. -/
theorem uv_dominance_sharp_vendored {S P τ : ℝ} (hS : 0 ≤ S) (hP : |P| ≤ S)
    (hτ : 2 * Real.pi * Real.exp (1 + 2 * S) ≤ τ) : 2 * P ≤ RH.Thesis.archKernel τ := by
  have hpi := Real.pi_pos
  have he : Real.exp 1 ≤ Real.exp (1 + 2 * S) := Real.exp_le_exp.2 (by linarith)
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_of_lt_of_le (by norm_num) Real.exp_one_gt_d9.le
  have hτ17 : 17 ≤ τ := by
    have : 2 * Real.pi * 2.718 ≤ 2 * Real.pi * Real.exp (1 + 2 * S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [Real.pi_gt_d2]
  have hτ0 : 0 < τ := by linarith
  have hlog : 1 + 2 * S ≤ Real.log (τ / (2 * Real.pi)) := by
    have h1 : Real.exp (1 + 2 * S) ≤ τ / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc 1 + 2 * S = Real.log (Real.exp (1 + 2 * S)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) h1
  have h17 : 17 / τ ≤ 1 := by rw [div_le_one hτ0]; exact hτ17
  have hk := archKernel_ge_log_sharp_vendored (by linarith : (3 : ℝ) ≤ τ)
  have := (abs_le.mp hP).2
  linarith

/-- With `S = 0`, `P = 0`: the kernel is nonnegative from `2 pi e` on. -/
theorem archKernel_nonneg_of_ge_vendored {τ : ℝ} (hτ : 2 * Real.pi * Real.exp 1 ≤ τ) :
    0 ≤ RH.Thesis.archKernel τ := by
  have := uv_dominance_sharp_vendored (S := 0) (P := 0) le_rfl (by simp) (by simpa using hτ)
  simpa using this

end RH.Plans.DigammaFix.ArchLogSharp
