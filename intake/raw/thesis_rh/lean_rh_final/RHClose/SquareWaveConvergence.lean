/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.LeibnizChebyshev
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# RHClose.SquareWaveConvergence — the Leibniz–Chebyshev square wave converges at every angle

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## Retraction of a false absence claim

`RiemannHypothesis/LeibnizChebyshev.lean:33` asserts, and `:103` repeats in the docstring of
`scaffold_squareWaveConverges`, that the pointwise convergence of the square-wave series at a
general angle is **"confirmed ABSENT from this tree's Mathlib pin"**. **That absence claim is
FALSE.** Both tools the classical proof needs are present in the pin, and this file uses them:

* **Dirichlet's test** — `Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded`
  (`.lake/packages/mathlib/Mathlib/Analysis/SpecificLimits/Normed.lean:738`; the monotone twin is
  at `:719`, and `norm_sum_neg_one_pow_le` at `:749`).
* **Abel's limit theorem** — `Real.tendsto_tsum_powerSeries_nhdsWithin_lt`
  (`.lake/packages/mathlib/Mathlib/Analysis/Complex/AbelLimit.lean:265`), itself derived from
  `Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzSet` (`:206`) /
  `…_stolzCone` (`:241`) / `Complex.tendsto_tsum_powerSeries_nhdsWithin_lt` (`:249`).

Two further pin facts do the boundary evaluation, also present:

* `Complex.arctan` and its disc expansion `Complex.hasSum_arctan`
  (`.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Complex/Arctan.lean:29` and `:120`).
* `Complex.continuousAt_clog` (`Mathlib/Analysis/SpecialFunctions/Complex/Log.lean:227`),
  `Complex.arg_eq_pi_div_two_iff` / `Complex.arg_eq_neg_pi_div_two_iff`
  (`Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean:259` / `:269`).

The template is `Mathlib/Analysis/Real/Pi/Leibniz.lean` — `Real.tendsto_sum_pi_div_four`, whose
own Mathlib proof is exactly the Abel argument reproduced here; the θ = 0 instance of this file's
theorem is that lemma, and `LeibnizChebyshev.squareWavePartialSum_zero_tendsto` is its transport.

## The search (terms shown)

Over `RiemannHypothesis/`, `ClassicalRH/`, `PrimeNumberTheoremAnd/`, `SpherePacking/`, `RHClose/`,
`Architect/`: `squareWave` (only `RiemannHypothesis/LeibnizChebyshev.lean`), `arctan`
(`RiemannHypothesis/SignResolvent.lean`, `PrimeNumberTheoremAnd/{Wiener,
ResidueCalcOnRectangles, GeneralMeromorphic}.lean` — all real `Real.arctan` uses, no series),
`tendsto_tsum_powerSeries` / `AbelLimit` / `stolz` (**no hits** — Abel's limit theorem is unused
anywhere in the three sibling corpora), `cauchySeq_series_mul_of_tendsto_zero_of_bounded` /
`tendsto_alternating_series` (only `RiemannHypothesis/RealZeros.lean:30,34,89,112`, the
alternating-series specialisation, not the general Dirichlet test), `fourier` (Plancherel/Mellin
machinery in `PolyaKernel.lean`, `LevyEnergy.lean`, `LatticeModel.lean`, no pointwise theorem).
So: the *fact* is new to the tree, but the *tools* were in Mathlib all along.

## What is proved (unconditional, no axioms, no `sorry`)

* `sqwOsc`, `sqwCoef` — the oscillating factor `(−1)ᵏ·cos((2k+1)θ)` and the full summand
  `((−1)ᵏ/(2k+1))·cos((2k+1)θ)` of `LeibnizChebyshev.squareWavePartialSum`.
* `two_cos_mul_sqwOsc` — the product-to-sum telescoping identity
  `2·cos θ·(−1)ᵏcos((2k+1)θ) = Gθ(k) − Gθ(k+1)` with `Gθ(k) = (−1)ᵏcos(2kθ)`.
* `abs_sum_sqwOsc_le` — the **Dirichlet bound**: `|∑_{k<n} (−1)ᵏcos((2k+1)θ)| ≤ 1/|cos θ|`,
  uniformly in `n`.
* `sqwCauchy` / `exists_tendsto_sum_sqwCoef` — **the convergence half**: the series converges
  (Dirichlet's test), with no identification of the limit.
* `sqwQuot_eq` — the boundary Möbius value `(1 + e^{iθ}i)/(1 − e^{iθ}i) = i·cos θ/(1 + sin θ)`,
  purely imaginary; the reason the limit is `±π/4` and nothing else.
* `arctan_circle_re` — **the boundary value**: `Re arctan(e^{iθ}) = (π/4)·sgn(cos θ)`.
* `tsum_eq_arctan_re` — the interior identity `(∑' k, aₖ(θ)·(x²)ᵏ)·x = Re arctan(x·e^{iθ})`.
* `tendsto_sum_sqwCoef` — `∑_{k<N} aₖ(θ) → (π/4)·sgn(cos θ)`.
* **`squareWaveConverges`** — the target: for every `θ` with `cos θ ≠ 0`,
  `squareWavePartialSum N θ → sgn(cos θ)`. This is exactly the statement of
  `RiemannHypothesis.LeibnizChebyshev.scaffold_squareWaveConverges`, so that axiom is retired:
  every downstream use (`signSeriesOp_tendsto_specOp_sgnR`) can be re-proved against
  `squareWaveConverges` with no change of statement.

## Tier

Theorem-grade, pure trio (`propext`, `Classical.choice`, `Quot.sound`) — verified by
`#print axioms` at the end of the file. Additive only; nothing outside `RHClose/` is touched.
-/

namespace RHClose.SquareWaveConvergence

open Filter Finset
open scoped Topology

/-! ## Part A — the Dirichlet bound on the oscillating partial sums -/

/-- The oscillating factor `(−1)ᵏ·cos((2k+1)θ)` of the square-wave series. -/
noncomputable def sqwOsc (θ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.cos ((2 * (k : ℝ) + 1) * θ)

/-- The full summand of `LeibnizChebyshev.squareWavePartialSum`. -/
noncomputable def sqwCoef (θ : ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * Real.cos ((2 * (k : ℝ) + 1) * θ)

/-- The telescoping potential `Gθ(k) = (−1)ᵏ·cos(2kθ)`. -/
noncomputable def sqwPot (θ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.cos (2 * (k : ℝ) * θ)

/-- **Product-to-sum telescoping.** `2·cos θ·(−1)ᵏcos((2k+1)θ) = Gθ(k) − Gθ(k+1)`. -/
theorem two_cos_mul_sqwOsc (θ : ℝ) (k : ℕ) :
    2 * Real.cos θ * sqwOsc θ k = sqwPot θ k - sqwPot θ (k + 1) := by
  have h1 : Real.cos ((2 * (k : ℝ) + 1) * θ + θ) + Real.cos ((2 * (k : ℝ) + 1) * θ - θ)
      = 2 * Real.cos ((2 * (k : ℝ) + 1) * θ) * Real.cos θ := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have e1 : (2 * (k : ℝ) + 1) * θ + θ = 2 * ((k : ℝ) + 1) * θ := by ring
  have e2 : (2 * (k : ℝ) + 1) * θ - θ = 2 * (k : ℝ) * θ := by ring
  rw [e1, e2] at h1
  simp only [sqwOsc, sqwPot]
  push_cast
  rw [pow_succ]
  linear_combination (-(-1 : ℝ) ^ k) * h1

/-- **The Dirichlet bound.** The partial sums of the oscillating factor are bounded, uniformly
in `n`, by `1/|cos θ|` — the classical `|∑ sin((2k+1)φ)| = sin²(nφ)/|sin φ| ≤ 1/|sin φ|`. -/
theorem abs_sum_sqwOsc_le (θ : ℝ) (hc : Real.cos θ ≠ 0) (n : ℕ) :
    |∑ k ∈ Finset.range n, sqwOsc θ k| ≤ 1 / |Real.cos θ| := by
  have key : 2 * Real.cos θ * ∑ k ∈ Finset.range n, sqwOsc θ k = sqwPot θ 0 - sqwPot θ n := by
    rw [Finset.mul_sum]
    simp_rw [two_cos_mul_sqwOsc]
    exact Finset.sum_range_sub' (sqwPot θ) n
  have h0 : sqwPot θ 0 = 1 := by simp [sqwPot]
  have hb : |sqwPot θ n| ≤ 1 := by
    simp only [sqwPot, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_cos_le_one _
  have habs : 2 * |Real.cos θ| * |∑ k ∈ Finset.range n, sqwOsc θ k| ≤ 2 := by
    have : |2 * Real.cos θ * ∑ k ∈ Finset.range n, sqwOsc θ k| ≤ 2 := by
      rw [key, h0]
      calc |1 - sqwPot θ n| ≤ |(1 : ℝ)| + |sqwPot θ n| := abs_sub _ _
        _ ≤ 1 + 1 := by rw [abs_one]; linarith
        _ = 2 := by norm_num
    calc 2 * |Real.cos θ| * |∑ k ∈ Finset.range n, sqwOsc θ k|
        = |2 * Real.cos θ * ∑ k ∈ Finset.range n, sqwOsc θ k| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 := this
  rw [le_div_iff₀ (abs_pos.mpr hc)]
  nlinarith [abs_nonneg (∑ k ∈ Finset.range n, sqwOsc θ k), abs_nonneg (Real.cos θ)]

/-! ## Part B — convergence, by Dirichlet's test (no identification of the limit) -/

/-- **Dirichlet's test applied.** The square-wave partial sums are Cauchy whenever `cos θ ≠ 0`. -/
theorem sqwCauchy (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    CauchySeq fun N => ∑ k ∈ Finset.range N, sqwCoef θ k := by
  have hanti : Antitone fun k : ℕ => 1 / (2 * (k : ℝ) + 1) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htend : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
    simp_rw [one_div]
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hbd : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, sqwOsc θ k‖ ≤ 1 / |Real.cos θ| := by
    intro n; rw [Real.norm_eq_abs]; exact abs_sum_sqwOsc_le θ hc n
  have hcau := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded htend hbd
  have heq : (fun N => ∑ k ∈ Finset.range N, (1 / (2 * (k : ℝ) + 1)) • sqwOsc θ k)
      = fun N => ∑ k ∈ Finset.range N, sqwCoef θ k := by
    funext N
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul, sqwCoef, sqwOsc]
    ring
  rwa [heq] at hcau

/-- **The convergence half.** The square-wave series converges at every angle with `cos θ ≠ 0`. -/
theorem exists_tendsto_sum_sqwCoef (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ Finset.range N, sqwCoef θ k) atTop (𝓝 l) :=
  cauchySeq_tendsto_of_complete (sqwCauchy θ hc)

/-! ## Part C — the boundary value of the complex arctangent -/

/-- `cos θ ≠ 0` forces `sin θ ≠ −1`, hence `1 + sin θ > 0`. -/
theorem one_add_sin_pos (θ : ℝ) (hc : Real.cos θ ≠ 0) : 0 < 1 + Real.sin θ := by
  rcases eq_or_lt_of_le (Real.neg_one_le_sin θ) with h | h
  · exfalso
    apply hc
    have h2 : Real.cos θ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    exact sq_eq_zero_iff.mp h2
  · linarith

/-- `e^{iθ}` in rectangular form. -/
theorem exp_theta_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I)
      = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The Möbius denominator is nonzero on the circle when `cos θ ≠ 0`. -/
theorem sqwDen_ne_zero (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) * Complex.I ≠ 0 := by
  intro h
  apply hc
  rw [exp_theta_I] at h
  have h2 := congrArg Complex.im h
  simpa using h2

/-- **The boundary Möbius value is purely imaginary**:
`(1 + e^{iθ}i)/(1 − e^{iθ}i) = i·cos θ/(1 + sin θ)`.  This one identity is the whole reason the
square wave's limit is `±π/4`: the Cayley image of the unit circle is the imaginary axis. -/
theorem sqwQuot_eq (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (1 + Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
        / (1 - Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
      = ((Real.cos θ / (1 + Real.sin θ) : ℝ) : ℂ) * Complex.I := by
  have hs := one_add_sin_pos θ hc
  have hden := sqwDen_ne_zero θ hc
  have h1s : (1 : ℂ) + ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact hs.ne'
  have hcs : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_one,
      Complex.ofReal_inj]
    exact Real.cos_sq_add_sin_sq θ
  have hdiv : ((Real.cos θ / (1 + Real.sin θ) : ℝ) : ℂ)
      = ((Real.cos θ : ℝ) : ℂ) / ((1 : ℂ) + ((Real.sin θ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  rw [div_eq_iff hden, exp_theta_I, hdiv, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff h1s]
  linear_combination (-1 : ℂ) * hcs +
    (((Real.sin θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) ^ 2 + ((Real.cos θ : ℝ) : ℂ) ^ 2
      + ((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ) * Complex.I) * Complex.I_sq

/-- `Re(−(i/2)·z) = Im z / 2`. -/
theorem neg_I_div_two_mul_re (z : ℂ) : (-Complex.I / 2 * z).re = z.im / 2 := by
  have h : (-Complex.I / 2 * z) = ((-1 / 2 : ℝ) : ℂ) * (z * Complex.I) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.mul_I_re]
  ring

/-- **The boundary value.** `Re arctan(e^{iθ}) = (π/4)·sgn(cos θ)`. -/
theorem arctan_circle_re (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (Complex.arctan (Complex.exp ((θ : ℂ) * Complex.I))).re
      = if 0 < Real.cos θ then Real.pi / 4 else -(Real.pi / 4) := by
  have hs := one_add_sin_pos θ hc
  simp only [Complex.arctan]
  rw [sqwQuot_eq θ hc, neg_I_div_two_mul_re, Complex.log_im]
  have hre : (((Real.cos θ / (1 + Real.sin θ) : ℝ) : ℂ) * Complex.I).re = 0 := by
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have him : (((Real.cos θ / (1 + Real.sin θ) : ℝ) : ℂ) * Complex.I).im
      = Real.cos θ / (1 + Real.sin θ) := by
    rw [Complex.mul_I_im, Complex.ofReal_re]
  by_cases hpos : 0 < Real.cos θ
  · rw [if_pos hpos]
    have harg : Complex.arg (((Real.cos θ / (1 + Real.sin θ) : ℝ) : ℂ) * Complex.I)
        = Real.pi / 2 := by
      rw [Complex.arg_eq_pi_div_two_iff]
      exact ⟨hre, by rw [him]; exact div_pos hpos hs⟩
    rw [harg]; ring
  · rw [if_neg hpos]
    have hneg : Real.cos θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    have harg : Complex.arg (((Real.cos θ / (1 + Real.sin θ) : ℝ) : ℂ) * Complex.I)
        = -(Real.pi / 2) := by
      rw [Complex.arg_eq_neg_pi_div_two_iff]
      exact ⟨hre, by rw [him]; exact div_neg_of_neg_of_pos hneg hs⟩
    rw [harg]; ring

/-! ## Part D — the interior identity and Abel's limit theorem -/

/-- **The interior identity.** For `0 < x < 1` the Abel-regularised series is the real part of
the complex arctangent inside the disc. -/
theorem tsum_eq_arctan_re (θ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' k : ℕ, sqwCoef θ k * (x ^ 2) ^ k) * x
      = (Complex.arctan ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
  have hE1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hnorm : ‖((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ < 1 := by
    rw [norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hA := Complex.hasSum_re (Complex.hasSum_arctan hnorm)
  have hterm : ∀ n : ℕ,
      ((-1 : ℂ) ^ n * ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * n + 1)
          / ((2 * n + 1 : ℕ) : ℂ)).re
        = sqwCoef θ n * (x ^ 2) ^ n * x := by
    intro n
    have h1 : ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * n + 1)
        = ((x ^ (2 * n + 1) : ℝ) : ℂ)
            * Complex.exp ((((2 * (n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [h1]
    have h2 : ((-1 : ℂ) ^ n * (((x ^ (2 * n + 1) : ℝ) : ℂ)
          * Complex.exp ((((2 * (n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I))
          / ((2 * n + 1 : ℕ) : ℂ))
        = ((((-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) : ℝ) : ℂ)
            * Complex.exp ((((2 * (n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp only [sqwCoef]
    rw [← pow_mul]
    ring
  simp only [hterm] at hA
  rw [← tsum_mul_right]
  exact hA.tsum_eq

/-- Continuity of `x ↦ Re arctan(x·e^{iθ})` at the boundary point `x = 1`. -/
theorem tendsto_arctan_re (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    Tendsto (fun x : ℝ => (Complex.arctan ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
      (𝓝[<] (1 : ℝ)) (𝓝 ((Complex.arctan (Complex.exp ((θ : ℂ) * Complex.I))).re)) := by
  have hs := one_add_sin_pos θ hc
  have hden := sqwDen_ne_zero θ hc
  have hone : (((1 : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
      = Complex.exp ((θ : ℂ) * Complex.I) := by norm_num
  have hden' : (1 : ℂ) - (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I ≠ 0 := by
    rw [hone]; exact hden
  have hf : ContinuousAt (fun x : ℝ =>
      (1 + ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)
        / (1 - ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)) 1 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact hden'
  have hslit : (1 + (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)
      / (1 - (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)
      ∈ Complex.slitPlane := by
    rw [hone, sqwQuot_eq θ hc]
    refine Or.inr ?_
    rw [Complex.mul_I_im, Complex.ofReal_re]
    exact div_ne_zero hc hs.ne'
  have hlog : ContinuousAt (fun x : ℝ => Complex.log
      ((1 + ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I)
        / (1 - ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I))) 1 :=
    hf.clog hslit
  have harc : ContinuousAt
      (fun x : ℝ => Complex.arctan ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 1 := by
    simp only [Complex.arctan]
    exact continuousAt_const.mul hlog
  have hre : ContinuousAt
      (fun x : ℝ => (Complex.arctan ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) 1 :=
    Complex.continuous_re.continuousAt.comp harc
  have h : Tendsto (fun x : ℝ => (Complex.arctan ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
      (𝓝[<] (1 : ℝ))
      (𝓝 ((Complex.arctan (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) :=
    hre.continuousWithinAt
  rwa [hone] at h

/-- **The scalar limit.** `∑_{k<N} ((−1)ᵏ/(2k+1))·cos((2k+1)θ) → (π/4)·sgn(cos θ)`. -/
theorem tendsto_sum_sqwCoef (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, sqwCoef θ k) atTop
      (𝓝 (if 0 < Real.cos θ then Real.pi / 4 else -(Real.pi / 4))) := by
  obtain ⟨l, hl⟩ := exists_tendsto_sum_sqwCoef θ hc
  have hval : l = if 0 < Real.cos θ then Real.pi / 4 else -(Real.pi / 4) := by
    have abel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hl
    have m : 𝓝[<] (1 : ℝ) ≤ 𝓝 1 := tendsto_nhdsWithin_of_tendsto_nhds fun _ a ↦ a
    have q : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · nth_rw 3 [← one_pow 2]
        exact Tendsto.pow ‹_› _
      · rw [eventually_iff_exists_mem]
        use Set.Ioo (-1) 1
        exact ⟨Ioo_mem_nhdsLT <| by simp,
          fun _ _ ↦ by rwa [Set.mem_Iio, sq_lt_one_iff_abs_lt_one, abs_lt, ← Set.mem_Ioo]⟩
    replace abel := (abel.comp q).mul m
    rw [mul_one] at abel
    have habel : Tendsto
        (fun x : ℝ => (Complex.arctan ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
        (𝓝[<] (1 : ℝ)) (𝓝 l) := by
      refine abel.congr' ?_
      rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy1 hy2
      rw [Real.dist_eq, abs_sub_lt_iff] at hy1
      rw [Set.mem_Iio] at hy2
      have hy0 : 0 < y := by linarith [hy1.1, hy1.2]
      simpa [Function.comp_def] using tsum_eq_arctan_re θ hy0 hy2
    have := tendsto_nhds_unique habel (tendsto_arctan_re θ hc)
    rw [this, arctan_circle_re θ hc]
  rwa [hval] at hl

/-! ## Part E — the target: `scaffold_squareWaveConverges`, proved -/

/-- **`squareWaveConverges` — the retirement of `scaffold_squareWaveConverges`.**  The
Leibniz–Chebyshev square-wave series converges pointwise to `sgn(cos θ)` at every angle where
`cos θ ≠ 0`.  Statement copied verbatim from `RiemannHypothesis.LeibnizChebyshev`'s axiom
(`LeibnizChebyshev.lean:105`); the docstring there claims this fact is absent from Mathlib, which
is false — see the header of this file. -/
theorem squareWaveConverges : ∀ θ : ℝ, Real.cos θ ≠ 0 →
    Filter.Tendsto (fun N => RiemannHypothesis.LeibnizChebyshev.squareWavePartialSum N θ)
      Filter.atTop (nhds (if 0 < Real.cos θ then (1 : ℝ) else -1)) := by
  intro θ hc
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrepr : ∀ N : ℕ, RiemannHypothesis.LeibnizChebyshev.squareWavePartialSum N θ
      = (4 / Real.pi) * ∑ k ∈ Finset.range N, sqwCoef θ k := fun _ => rfl
  simp_rw [hrepr]
  have h := (tendsto_sum_sqwCoef θ hc).const_mul (4 / Real.pi)
  convert h using 2
  by_cases hpos : 0 < Real.cos θ
  · rw [if_pos hpos, if_pos hpos]; field_simp
  · rw [if_neg hpos, if_neg hpos]; field_simp

/-! ## Part F — the downstream cone, re-proved with no axiom -/

section Operator

open RiemannHypothesis.LeibnizChebyshev RiemannHypothesis.SpectralCalculus
  RiemannHypothesis.SpectralBridge

variable {n : ℕ}

/-- **The operator-level theorem, now unconditional.**  Verbatim the statement of
`RiemannHypothesis.LeibnizChebyshev.signSeriesOp_tendsto_specOp_sgnR`, but proved against
`squareWaveConverges` instead of the axiom `scaffold_squareWaveConverges`: for any symmetric `T`
whose spectrum is entirely nonzero and bounded by radius `r`, the truncated Chebyshev sign series
converges strongly to the spectral sign operator `specOp _ _ sgnR`.  Its presence here is the
demonstration that retiring the axiom costs the downstream cone nothing. -/
theorem signSeriesOp_tendsto_specOp_sgnR {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) {r : ℝ} (hr : 0 < r)
    (hnz : ∀ i, hT.eigenvalues hn i ≠ 0) (hbd : ∀ i, |hT.eigenvalues hn i| ≤ r) (x : Vec n) :
    Filter.Tendsto (fun N => signSeriesOp hT hn r N x) Filter.atTop
      (nhds (RiemannHypothesis.SpectralCalculus.specOp hT hn sgnR x)) := by
  have hLHS : ∀ N, signSeriesOp hT hn r N x =
      ∑ i, (squareWavePartialSum N (Real.arccos (hT.eigenvalues hn i / r)) *
        (hT.eigenvectorBasis hn).repr x i) • hT.eigenvectorBasis hn i :=
    fun N => RiemannHypothesis.SpectralCalculus.specOp_apply hT hn _ x
  have hRHS : RiemannHypothesis.SpectralCalculus.specOp hT hn sgnR x =
      ∑ i, (sgnR (hT.eigenvalues hn i) * (hT.eigenvectorBasis hn).repr x i) •
        hT.eigenvectorBasis hn i :=
    RiemannHypothesis.SpectralCalculus.specOp_apply hT hn sgnR x
  simp_rw [hLHS, hRHS]
  apply tendsto_finset_sum
  intro i _
  set t := hT.eigenvalues hn i with htdef
  have ht0 : t ≠ 0 := hnz i
  have htr : |t| ≤ r := hbd i
  have hcosθ : Real.cos (Real.arccos (t / r)) ≠ 0 := by
    have hb1 : -1 ≤ t / r := by rw [le_div_iff₀ hr]; nlinarith [abs_le.mp htr]
    have hb2 : t / r ≤ 1 := by rw [div_le_one hr]; nlinarith [abs_le.mp htr]
    rw [Real.cos_arccos hb1 hb2]
    exact div_ne_zero ht0 hr.ne'
  have hscalar := squareWaveConverges (Real.arccos (t / r)) hcosθ
  rw [← sgnR_eq_polar_target hr ht0 htr] at hscalar
  exact (hscalar.mul_const ((hT.eigenvectorBasis hn).repr x i)).smul_const
    (hT.eigenvectorBasis hn i)

end Operator

/-! ## Part G — receipts -/

/-- The statement of `squareWaveConverges` is *definitionally identical* to the statement of the
axiom `RiemannHypothesis.LeibnizChebyshev.scaffold_squareWaveConverges`: this `example`
typechecks only if the two `Prop`s are the same, so the axiom is retirable verbatim. -/
example : RiemannHypothesis.LeibnizChebyshev.scaffold_squareWaveConverges = squareWaveConverges :=
  rfl

-- Pure trio only: `propext`, `Classical.choice`, `Quot.sound`.
#print axioms squareWaveConverges
#print axioms signSeriesOp_tendsto_specOp_sgnR
#print axioms tendsto_sum_sqwCoef
#print axioms arctan_circle_re
#print axioms abs_sum_sqwOsc_le
#print axioms exists_tendsto_sum_sqwCoef

end RHClose.SquareWaveConvergence
