import RiemannHypothesis.SpectralCalculus
import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# `LeibnizChebyshev` — the sign operator as a Leibniz–Chebyshev series, spectrally

Original mandate, item 1: "the sign operator is a Leibniz–Chebyshev series on the Ramanujan block."
Writing a cuspidal eigenvalue as `a = r·cos θ` (`r` the Deligne radius, `2√2` at 167), the classical
square-wave Fourier series gives `sgn(cos θ) = (4/π)·Σₖ (−1)ᵏ·cos((2k+1)θ)/(2k+1)`, and Chebyshev's
`T_n(cos θ) = cos(nθ)` turns this into a series of Chebyshev polynomials evaluated AT the operator
(`SpectralCalculus.specOp_eq_aeval`: literally the polynomial-in-the-Hecke-operator object). This
file lands the SCALAR square-wave series (the θ = 0 instance, exactly, from Mathlib's own Leibniz
series for `π`) and the OPERATOR-level strong convergence of the truncated series to
`SpectralCalculus.specOp _ _ sgnR`, conditional on the scalar series' convergence at every angle —
the one piece absent from Mathlib (a Dirichlet-type pointwise Fourier convergence theorem for a
discontinuous function), scaffolded per the loosened rule, named and quantified in full.

## The rebuild rule, discharged (terms shown)

`Mathlib/Analysis/Real/Pi/Leibniz.lean` (READ WHOLE) — `Real.tendsto_sum_pi_div_four : Tendsto
(fun k => ∑ i ∈ range k, (-1)^i/(2*i+1)) atTop (𝓝 (π/4))`, proved via Abel's limit theorem applied
to the Maclaurin series of `arctan` — exactly the fact the dispatch's own search question named
("`Real.tendsto_sum_pi_div_four` exists? SEARCH") — confirmed to exist, used below unconditionally
(the θ = 0 instance of the square-wave series is a genuine theorem, not a scaffold).
`RiemannHypothesis/SpectralCalculus.lean` (this session, same dispatch) — `specOp`, `specOp_apply`,
the coordinate-expansion toolkit the operator convergence proof is built on.

New search (terms shown, general pointwise/Dirichlet Fourier convergence for a discontinuous
function): `Mathlib/Analysis/Fourier/*.lean` — `AddCircle.lean` carries Fourier-series machinery for
`L²`/continuous functions (Parseval, `hasSum_fourier_series_of_summable`-style results), no pointwise
convergence theorem for a function with a jump discontinuity; `Mathlib/Analysis/Real/Pi/*.lean` —
`Leibniz.lean` (the θ=0 point value only), `Bounds.lean`, `Wallis.lean`, `Chudnovsky.lean`, no general
angle. **Confirmed absence**: no Dirichlet-type pointwise Fourier convergence theorem for the square
wave at a general angle exists in this tree's Mathlib pin. `scaffold_squareWaveConverges` below names
exactly that gap.

## What is proved (unconditional)

* `squareWavePartialSum` — the scalar partial sum, `(4/π)·Σ_{k<N} (−1)ᵏ·cos((2k+1)θ)/(2k+1)`.
* `squareWavePartialSum_zero_tendsto` — **the θ = 0 case, unconditionally, from Mathlib's own
  Leibniz series** — `Tendsto (squareWavePartialSum · 0) atTop (𝓝 1)`, matching `sgn(cos 0) = 1`.
* `signSeriesOp_tendsto_specOp_sgnR` — **the operator-level theorem**: GIVEN
  `scaffold_squareWaveConverges`, for any symmetric `T` whose every eigenvalue is nonzero and within
  radius `r > 0`, the truncated Chebyshev sign series converges STRONGLY (pointwise in `x`) to
  `SpectralCalculus.specOp _ _ sgnR` — i.e. to the ACTUAL spectral sign operator (already
  well-defined, unconditionally, via `specOp` — the series is an analytic REPRESENTATION of it, not
  a definitional necessity).

## The scaffold (per the loosened rule)

* `scaffold_squareWaveConverges` — the general pointwise convergence of the Leibniz–Chebyshev
  square-wave series, at every angle where `cos θ ≠ 0`. Classically true (Dirichlet's test for
  Fourier series at a point of bounded variation where the function is locally monotone / one-sided
  differentiable); absent from Mathlib (confirmed above). Discharges to: a general Dirichlet-type
  pointwise-convergence theorem for the square wave, or a from-scratch proof by Abel summation /
  Dirichlet kernel estimates at a fixed angle, neither attempted tonight beyond the θ=0 instance.

## Tier

`squareWavePartialSum_zero_tendsto`: theorem-grade, pure trio (verified below).
`signSeriesOp_tendsto_specOp_sgnR`: theorem-grade modulo the one named scaffold (verified below: pure
trio + `scaffold_squareWaveConverges` only). Additive only.
-/

namespace RiemannHypothesis.LeibnizChebyshev

open RiemannHypothesis.SpectralCalculus RiemannHypothesis.SpectralBridge
open scoped InnerProductSpace

variable {n : ℕ}

/-! ## Part A — the scalar square-wave series -/

/-- `sgn`, the total sign function used spectrally throughout this dispatch (`+1` at `0`). -/
noncomputable def sgnR (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- **The Leibniz–Chebyshev square-wave partial sum.** -/
noncomputable def squareWavePartialSum (N : ℕ) (θ : ℝ) : ℝ :=
  (4 / Real.pi) * ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
    Real.cos ((2 * (k : ℝ) + 1) * θ)

/-- **The θ = 0 case, unconditionally**: the series collapses to Mathlib's own Leibniz series for
`π`, `(4/π)·(π/4) = 1 = sgn(cos 0)`. -/
theorem squareWavePartialSum_zero_tendsto :
    Filter.Tendsto (fun N => squareWavePartialSum N 0) Filter.atTop (nhds 1) := by
  have hcollapse : ∀ N, squareWavePartialSum N 0 =
      (4 / Real.pi) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
    intro N
    unfold squareWavePartialSum
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  simp_rw [hcollapse]
  have hpi : (4 : ℝ) / Real.pi * (Real.pi / 4) = 1 := by
    field_simp
  have h := Real.tendsto_sum_pi_div_four.const_mul (4 / Real.pi)
  rwa [hpi] at h

/-! ## Part B — the scaffold: general pointwise convergence -/

/-- **`scaffold_squareWaveConverges`.** The Leibniz–Chebyshev square-wave series converges
pointwise to `sgn(cos θ)` at every angle where `cos θ ≠ 0` — the classical Dirichlet-type Fourier
convergence fact, confirmed ABSENT from this tree's Mathlib pin (search above). The θ = 0 instance
is `squareWavePartialSum_zero_tendsto`, proved, not scaffolded. -/
axiom scaffold_squareWaveConverges :
    ∀ θ : ℝ, Real.cos θ ≠ 0 →
      Filter.Tendsto (fun N => squareWavePartialSum N θ) Filter.atTop
        (nhds (if 0 < Real.cos θ then (1 : ℝ) else -1))

/-! ## Part C — the operator-level convergence -/

/-- **The truncated Chebyshev sign-series operator**, at radius `r`: the spectral calculus applied
to `θ ↦ squareWavePartialSum N θ` composed with the polar angle `arccos(t/r)`. -/
noncomputable def signSeriesOp {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (r : ℝ) (N : ℕ) : Vec n →ₗ[ℝ] Vec n :=
  SpectralCalculus.specOp hT hn (fun t => squareWavePartialSum N (Real.arccos (t / r)))

/-- **`sgnR` is the polar sign**: for `0 < r`, `t ≠ 0`, `|t| ≤ r`, `sgnR t` equals the square wave's
target value at `θ = arccos(t/r)`. -/
theorem sgnR_eq_polar_target {r t : ℝ} (hr : 0 < r) (ht0 : t ≠ 0) (htr : |t| ≤ r) :
    sgnR t = if 0 < Real.cos (Real.arccos (t / r)) then (1 : ℝ) else -1 := by
  have hb1 : -1 ≤ t / r := by rw [le_div_iff₀ hr]; nlinarith [abs_le.mp htr]
  have hb2 : t / r ≤ 1 := by rw [div_le_one hr]; nlinarith [abs_le.mp htr]
  rw [Real.cos_arccos hb1 hb2]
  have hiff : 0 < t / r ↔ 0 < t := by rw [lt_div_iff₀ hr]; simp
  unfold sgnR
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · rw [if_neg (not_le.mpr hneg), if_neg (by rw [hiff]; exact not_lt.mpr hneg.le)]
  · rw [if_pos hpos.le, if_pos (by rw [hiff]; exact hpos)]

/-- **THE OPERATOR-LEVEL THEOREM.** Given the scaffold, for any symmetric `T` whose spectrum is
entirely nonzero and bounded by radius `r` (the Deligne radius, `2√2` at 167 — the a₂ = 0 kernel
mode is exactly the excluded case, per the ledger's own caveat), the truncated Chebyshev sign
series converges STRONGLY (pointwise in `x`) to `specOp _ _ sgnR` — the actual, already
well-defined (unconditionally) spectral sign operator. The series is an analytic REPRESENTATION of
`specOp _ _ sgnR`, not a definitional necessity: `specOp _ _ sgnR` exists and is symmetric
(`SpectralCalculus.specOp_isSymmetric`) with no series or convergence needed at all. -/
theorem signSeriesOp_tendsto_specOp_sgnR {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) {r : ℝ} (hr : 0 < r)
    (hnz : ∀ i, hT.eigenvalues hn i ≠ 0) (hbd : ∀ i, |hT.eigenvalues hn i| ≤ r) (x : Vec n) :
    Filter.Tendsto (fun N => signSeriesOp hT hn r N x) Filter.atTop
      (nhds (SpectralCalculus.specOp hT hn sgnR x)) := by
  have hLHS : ∀ N, signSeriesOp hT hn r N x =
      ∑ i, (squareWavePartialSum N (Real.arccos (hT.eigenvalues hn i / r)) *
        (hT.eigenvectorBasis hn).repr x i) • hT.eigenvectorBasis hn i :=
    fun N => SpectralCalculus.specOp_apply hT hn _ x
  have hRHS : SpectralCalculus.specOp hT hn sgnR x =
      ∑ i, (sgnR (hT.eigenvalues hn i) * (hT.eigenvectorBasis hn).repr x i) •
        hT.eigenvectorBasis hn i :=
    SpectralCalculus.specOp_apply hT hn sgnR x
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
  have hscalar := scaffold_squareWaveConverges (Real.arccos (t / r)) hcosθ
  rw [← sgnR_eq_polar_target hr ht0 htr] at hscalar
  exact (hscalar.mul_const ((hT.eigenvectorBasis hn).repr x i)).smul_const
    (hT.eigenvectorBasis hn i)

end RiemannHypothesis.LeibnizChebyshev
