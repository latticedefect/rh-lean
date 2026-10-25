/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnGeneral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# RHClose.CanonicalForm — the genus-1 canonical form, the classical site measures, and the Gaussian
average of the flow (skeleton, 2026-09-06)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## What this file lands (drafted against the five paper notes under `Refs/papers/`)

1. **The Gaussian factor** `e^{−Bz²}`, `B ≥ 0`, is in the strip class at `Δ = 0` — the approximants
   `(1 − Bz²/m)^m` have the real roots `±√(m/B)` (Lieb–Sokal 1981 Lemma 3.4 / Newman–Wu 2019 Prop. 13:
   the genus-1 canonical form `e^{−Bz²}∏(1 − z²/y_k²)` with `B ≥ 0`). Degenerate case `B = 0`: the
   constant `1`, already `stripApprox_const`.
2. **The classical site measures as members of the class**: `cos` (the Ising site measure
   `½(δ₁ + δ₋₁)`, the free spin of Lee–Yang) and `sin` (its odd companion) are locally uniform limits
   of the binomial approximants `½[(1 + iz/m)^m ± (1 − iz/m)^m]`, whose roots are real by the
   modulus identity `|1 + iz/m|² − |1 − iz/m|² = −4 Im z / m` (the same identity as
   `WaveDoor.pair_norm_sq_diff` and `PhaseDoor.real_poly_phaseAvg_realRooted`: the approximant IS
   `phaseAvg ((−i/m)^m) m (X^m)`). Mathlib's `Complex.tendsto_euler_sin_prod` is pointwise only, so
   the binomial route is the one that lands in `RealRootedApprox`.
3. **The canonical form's partial products** `e^{−Bz²}∏_{k<n}(1 − z²/y_k²)` are in `StripApprox 0`;
   any locally uniform limit of them is in `RealRootedApprox` (the "⇐" half of Lieb–Sokal 3.4,
   stated for limits of partial products — the honest kernel form, no `tprod`).
4. **Rodgers–Tao's Gaussian-average identity** (their (14)–(15)) in our normalisation: for `t' < t`,
   `H t' z = ∫ G_{t−t'}(y) · H t (z + y) dy` with `G_s(y) = (4πs)^{−1/2} e^{−y²/(4s)}` — the flow
   backward in `t` is heat forward: a Gaussian convolution in the real direction. Stands on Mathlib's
   `integral_cexp_neg_mul_sq_add_real_mul_I` (`∫ e^{−by² + cyi} dy = √(π/b) e^{−c²/(4b)}`) and
   `DeBruijnNewman.integrable_integrand`.

## Corpus files this file stands on

`RHClose/StripApproxAlgebra.lean` (`stripApprox_const`, `stripApprox_of_poly`, `stripApprox_mul`,
`stripApprox_finset_prod`, `stripApprox_exp_linear` — its locally-uniform `(1 + az/m)^m → e^{az}`
technique is the model for `tendsto_gaussPoly` and `tendsto_cosPoly_cos`), `RHClose/WaveDoor.lean`
(`StripApprox`, `pair_norm_sq_diff`), `RHClose/PhaseDoor.lean` (`real_poly_phaseAvg_realRooted`),
`RHClose/LaguerrePolya.lean` (`RealRootedApprox`), `RHClose/StripApproxAlgebra.lean`
(`realRootedApprox_of_stripApprox_zero`, `stripApprox_of_tendstoLocallyUniformly`),
`RHClose/DeBruijnNewman.lean` (`H`, `integrable_integrand`, `integrable_majorant`),
`RHClose/DeBruijnGeneral.lean` (`phi_superGaussian`, `heat_integrable`), Mathlib
`Analysis/SpecialFunctions/Gaussian/FourierTransform.lean` (`integral_cexp_neg_mul_sq_add_real_mul_I`,
`integrable_cexp_neg_mul_sq_add_real_mul_I`), `Analysis/SpecialFunctions/Complex/LogBounds.lean`
(`Complex.tendsto_one_add_div_pow_exp`), `MeasureTheory/Integral/Prod.lean` (`integral_integral_swap`),
`Analysis/SpecialFunctions/Trigonometric/EulerSineProd.lean` (pointwise Euler product — NOT used).

Every statement below is a `sorry` for the filler. The two absolute rules: (i) no statement is
weakened or changed — if one is false, leave its `sorry`, prove the corrected version as a NEW
theorem, and report; (ii) `#print axioms` on every public theorem must be the trio.
-/

namespace RHClose.CanonicalForm

open Complex Filter Topology MeasureTheory Polynomial
open RiemannHypothesis.PolyaKernel RHClose.DeBruijnNewman RHClose.WaveDoor RHClose.StripApproxAlgebra
  RHClose.LaguerrePolya RHClose.DeBruijnGeneral

noncomputable section

/-- For any nonnegative constant `C` and threshold `t > 0`, `C / (k+1) < t` eventually
(re-derived: the copy in `StripApproxAlgebra.lean` is `private`, file-scoped). -/
private theorem eventually_div_lt_aux (C t : ℝ) (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, C / ((k : ℝ) + 1) < t := by
  have hC : Tendsto (fun k : ℕ => C * (1 / ((k : ℝ) + 1))) atTop (nhds (C * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  rw [mul_zero] at hC
  have hev := hC.eventually (isOpen_Iio.mem_nhds ht)
  filter_upwards [hev] with k hk
  rwa [div_eq_mul_one_div]

/-- **`(1 + w/(m+1))^(m+1) → e^w` locally uniformly on `ℂ`**, for the free complex variable `w`
ranging over compact sets — the model is `StripApproxAlgebra.stripApprox_exp_linear`'s uniform
bound (`Complex.norm_log_one_add_sub_self_le`, `Complex.norm_exp_sub_one_le`), stripped of the
polynomial-root bookkeeping since only the convergence itself is needed here. Stated as a private
helper so both `tendsto_gaussPoly` (composed with `w = -B z²`) and the public
`tendstoLocallyUniformly_one_add_div_pow_exp` below can stand on it. -/
private theorem tendsto_one_add_div_pow_exp_locally_uniform_aux :
    TendstoLocallyUniformly (fun (m : ℕ) (w : ℂ) => (1 + w / ((m : ℂ) + 1)) ^ (m + 1))
      Complex.exp atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R0 : ℝ := max R 0 with hR0def
  have hR0nonneg : 0 ≤ R0 := le_max_right _ _
  have hKR0 : K ⊆ Metric.closedBall (0 : ℂ) R0 :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  set M : ℝ := Real.exp R0 with hMdef
  have hMpos : 0 < M := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc1 : ∀ᶠ k : ℕ in atTop, R0 / ((k : ℝ) + 1) < 1 / 2 :=
    eventually_div_lt_aux R0 (1 / 2) (by norm_num)
  have hc2 : ∀ᶠ k : ℕ in atTop, (R0 ^ 2) / ((k : ℝ) + 1) < 1 :=
    eventually_div_lt_aux (R0 ^ 2) 1 (by norm_num)
  have hc3 : ∀ᶠ k : ℕ in atTop, (R0 ^ 2) / ((k : ℝ) + 1) < ε / (2 * M) :=
    eventually_div_lt_aux (R0 ^ 2) (ε / (2 * M)) (by positivity)
  filter_upwards [hc1, hc2, hc3] with k hk1 hk2 hk3 w hwK
  have hwR0 : ‖w‖ ≤ R0 := by
    have hwmem := hKR0 hwK
    simpa [Metric.mem_closedBall, dist_eq_norm] using hwmem
  set ww : ℂ := w / ((k : ℂ) + 1) with hwwdef
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hwwnorm : ‖ww‖ ≤ R0 / ((k : ℝ) + 1) := by
    have heq : ‖ww‖ = ‖w‖ / ((k : ℝ) + 1) := by
      rw [hwwdef, norm_div]
      congr 1
      rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hk1pos]
    rw [heq]
    gcongr
  have hwwnormlt : ‖ww‖ < 1 / 2 := lt_of_le_of_lt hwwnorm hk1
  have hwwnormlt1 : ‖ww‖ < 1 := lt_trans hwwnormlt (by norm_num)
  have hww1ne : (1 + ww) ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hwwnormlt1)
  have hpow_eq : (1 + ww) ^ (k + 1) = Complex.exp (((k : ℂ) + 1) * Complex.log (1 + ww)) := by
    conv_lhs => rw [← Complex.exp_log hww1ne]
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hkww : ((k : ℂ) + 1) * ww = w := by
    have hkne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk1pos.ne'
    rw [hwwdef]
    field_simp
  set δ : ℂ := ((k : ℂ) + 1) * (Complex.log (1 + ww) - ww) with hδdef
  have hexp_eq : ((k : ℂ) + 1) * Complex.log (1 + ww) = w + δ := by
    rw [hδdef]
    rw [mul_sub, hkww]
    ring
  have hδnorm_le : ‖δ‖ ≤ R0 ^ 2 / ((k : ℝ) + 1) := by
    have hlogbound := Complex.norm_log_one_add_sub_self_le hwwnormlt1
    have hnormkc : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk1pos]
    rw [hδdef, norm_mul, hnormkc]
    have hinvbound : (1 - ‖ww‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith : (0 : ℝ) < 1 - ‖ww‖) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hstep : ‖ww‖ ^ 2 * (1 - ‖ww‖)⁻¹ / 2 ≤ ‖ww‖ ^ 2 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg ‖ww‖, hinvbound]
    have hwsqbound : ((k : ℝ) + 1) * ‖ww‖ ^ 2 ≤ (R0 ^ 2) / ((k : ℝ) + 1) := by
      have h2 : ‖ww‖ ^ 2 ≤ (R0 / ((k : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hwwnorm 2
      calc ((k : ℝ) + 1) * ‖ww‖ ^ 2
          ≤ ((k : ℝ) + 1) * (R0 / ((k : ℝ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hk1pos.le
        _ = (R0 ^ 2) / ((k : ℝ) + 1) := by field_simp
    calc ((k : ℝ) + 1) * ‖Complex.log (1 + ww) - ww‖
        ≤ ((k : ℝ) + 1) * (‖ww‖ ^ 2 * (1 - ‖ww‖)⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left hlogbound hk1pos.le
      _ ≤ ((k : ℝ) + 1) * ‖ww‖ ^ 2 := mul_le_mul_of_nonneg_left hstep hk1pos.le
      _ ≤ (R0 ^ 2) / ((k : ℝ) + 1) := hwsqbound
  have hδnorm1 : ‖δ‖ ≤ 1 := le_trans hδnorm_le hk2.le
  have hδnormeps : ‖δ‖ < ε / (2 * M) := lt_of_le_of_lt hδnorm_le hk3
  have hexpbound : ‖Complex.exp w‖ ≤ M := by
    rw [Complex.norm_exp]
    rw [hMdef]
    apply Real.exp_le_exp.mpr
    exact w.re_le_norm.trans hwR0
  have hsubbound : ‖Complex.exp δ - 1‖ ≤ 2 * ‖δ‖ := Complex.norm_exp_sub_one_le hδnorm1
  show dist (Complex.exp w) ((1 + w / ((k : ℂ) + 1)) ^ (k + 1)) < ε
  rw [← hwwdef]
  have hfinal : dist (Complex.exp w) ((1 + ww) ^ (k + 1)) < ε := by
    rw [hpow_eq, hexp_eq, dist_eq_norm]
    have hfactor : Complex.exp w - Complex.exp (w + δ)
        = Complex.exp w * (1 - Complex.exp δ) := by
      rw [Complex.exp_add]
      ring
    rw [hfactor, norm_mul]
    have hbound2 : ‖(1 : ℂ) - Complex.exp δ‖ ≤ 2 * ‖δ‖ := by
      rw [show (1 : ℂ) - Complex.exp δ = -(Complex.exp δ - 1) by ring, norm_neg]
      exact hsubbound
    calc ‖Complex.exp w‖ * ‖(1 : ℂ) - Complex.exp δ‖
        ≤ M * (2 * ‖δ‖) := by
          apply mul_le_mul hexpbound hbound2 (norm_nonneg _) hMpos.le
      _ < M * (2 * (ε / (2 * M))) := by
          apply mul_lt_mul_of_pos_left _ hMpos
          linarith
      _ = ε := by field_simp
  exact hfinal

/-! ## 1. The Gaussian factor `e^{−Bz²}` -/

/-- The real polynomial `(1 − (B/(m+1)) X²)^(m+1)`: the `m`-th approximant of `e^{−Bz²}`. -/
def gaussPoly (B : ℝ) (m : ℕ) : ℝ[X] := (1 - C (B / ((m : ℝ) + 1)) * X ^ 2) ^ (m + 1)

theorem aeval_gaussPoly (B : ℝ) (m : ℕ) (z : ℂ) :
    aeval z (gaussPoly B m) = (1 - ((B / ((m : ℝ) + 1) : ℝ) : ℂ) * z ^ 2) ^ (m + 1) := by
  unfold gaussPoly; simp [map_pow, aeval_sub, aeval_mul, aeval_C, aeval_X, aeval_one, Complex.coe_algebraMap]

/-- For `B ≥ 0` every root of `gaussPoly B m` is real (`z² = (m+1)/B ≥ 0`; no roots when `B = 0`). -/
theorem gaussPoly_roots_real (B : ℝ) (hB : 0 ≤ B) (m : ℕ) (z : ℂ) (hz : aeval z (gaussPoly B m) = 0) :
    z.im = 0 := by
  rw [aeval_gaussPoly] at hz
  have hbase : (1 : ℂ) - ((B / ((m : ℝ) + 1) : ℝ) : ℂ) * z ^ 2 = 0 :=
    pow_eq_zero_iff (Nat.succ_ne_zero m) |>.mp hz
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · exfalso
    rw [← hB0] at hbase
    simp at hbase
  · have hBne : (B / ((m : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    set r : ℝ := B / ((m : ℝ) + 1) with hrdef
    have h1 : (r : ℂ) * z ^ 2 = 1 := by linear_combination -hbase
    have hre0 : r * (z.re ^ 2 - z.im ^ 2) = 1 := by
      have := congrArg Complex.re h1
      simp only [sq, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.one_re,
        zero_mul, sub_zero] at this
      linarith [this]
    have him0 : r * (2 * z.re * z.im) = 0 := by
      have := congrArg Complex.im h1
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.one_im, zero_mul] at this
      linarith [this]
    have him : 2 * z.re * z.im = 0 := by
      rcases mul_eq_zero.mp him0 with h2 | h2
      · exact absurd h2 hBne
      · exact h2
    have hre : r * (z.re ^ 2 - z.im ^ 2) = 1 := hre0
    have hrpos : 0 < r := by rw [hrdef]; positivity
    rcases mul_eq_zero.mp him with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exfalso
        rw [h3] at hre
        nlinarith [mul_nonneg hrpos.le (sq_nonneg z.im), hre]
    · exact h2

/-- `(1 − Bz²/(m+1))^(m+1) → e^{−Bz²}` locally uniformly, for every real `B`. -/
theorem tendsto_gaussPoly (B : ℝ) :
    TendstoLocallyUniformly (fun m (z : ℂ) => aeval z (gaussPoly B m))
      (fun z => Complex.exp (-(B : ℂ) * z ^ 2)) atTop := by
  have hcomp := tendsto_one_add_div_pow_exp_locally_uniform_aux.comp
    (fun z : ℂ => -(B : ℂ) * z ^ 2) (by fun_prop)
  have heq : (fun (m : ℕ) (z : ℂ) => aeval z (gaussPoly B m))
      = fun (m : ℕ) (z : ℂ) => (1 + (-(B : ℂ) * z ^ 2) / ((m : ℂ) + 1)) ^ (m + 1) := by
    funext m z
    rw [aeval_gaussPoly]
    congr 1
    push_cast
    ring
  rw [heq]
  exact hcomp

/-- **The Gaussian factor is in the class**: `e^{−Bz²} ∈ StripApprox 0` for `B ≥ 0`. -/
theorem stripApprox_exp_neg_sq (B : ℝ) (hB : 0 ≤ B) :
    StripApprox 0 (fun z => Complex.exp (-(B : ℂ) * z ^ 2)) :=
  ⟨gaussPoly B, fun m z hz => by rw [gaussPoly_roots_real B hB m z hz]; norm_num, tendsto_gaussPoly B⟩

theorem realRootedApprox_exp_neg_sq (B : ℝ) (hB : 0 ≤ B) :
    RealRootedApprox (fun z => Complex.exp (-(B : ℂ) * z ^ 2)) :=
  realRootedApprox_of_stripApprox_zero (stripApprox_exp_neg_sq B hB)

/-! ## 2. The classical site measures: `cos` and `sin` -/

/-- The binomial approximant of `cos`: `½[(1 + iz/(m+1))^(m+1) + (1 − iz/(m+1))^(m+1)]` as a
complex polynomial. -/
def cosPoly (m : ℕ) : ℂ[X] :=
  C (1 / 2 : ℂ) * ((1 + C (I / ((m : ℂ) + 1)) * X) ^ (m + 1) + (1 - C (I / ((m : ℂ) + 1)) * X) ^ (m + 1))

/-- The binomial approximant of `sin`: `(1/(2i))[(1 + iz/(m+1))^(m+1) − (1 − iz/(m+1))^(m+1)]`. -/
def sinPoly (m : ℕ) : ℂ[X] :=
  C (1 / (2 * I) : ℂ) * ((1 + C (I / ((m : ℂ) + 1)) * X) ^ (m + 1) - (1 - C (I / ((m : ℂ) + 1)) * X) ^ (m + 1))

theorem eval_cosPoly (m : ℕ) (z : ℂ) :
    (cosPoly m).eval z = (1 / 2 : ℂ) * ((1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) + (1 - I * z / ((m : ℂ) + 1)) ^ (m + 1)) := by
  unfold cosPoly; simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one]; ring_nf

theorem eval_sinPoly (m : ℕ) (z : ℂ) :
    (sinPoly m).eval z = (1 / (2 * I) : ℂ) * ((1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) - (1 - I * z / ((m : ℂ) + 1)) ^ (m + 1)) := by
  unfold sinPoly; simp only [eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one]; ring_nf

/-- **The modulus identity** behind both approximants: `|1 + iz/c|² − |1 − iz/c|² = −4 Im z / c`
for real `c ≠ 0` (cf. `WaveDoor.pair_norm_sq_diff`). -/
theorem binomial_norm_sq_diff (c : ℝ) (hc : c ≠ 0) (z : ℂ) :
    ‖1 + I * z / (c : ℂ)‖ ^ 2 - ‖1 - I * z / (c : ℂ)‖ ^ 2 = -4 * z.im / c := by
  have hueq : I * z / (c : ℂ) = ((1 / c : ℝ) : ℂ) * (I * z) := by
    push_cast
    field_simp
  have hure : (I * z / (c : ℂ)).re = -z.im / c := by
    rw [hueq]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have huim : (I * z / (c : ℂ)).im = z.re / c := by
    rw [hueq]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  rw [hure, huim]
  ring

/-- Off the real axis the two `(m+1)`-th powers have different moduli, so their sum is nonzero. -/
theorem cosPoly_roots_real (m : ℕ) (z : ℂ) (hz : (cosPoly m).eval z = 0) : z.im = 0 := by
  by_contra him
  rw [eval_cosPoly] at hz
  have hsum0 : (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) + (1 - I * z / ((m : ℂ) + 1)) ^ (m + 1) = 0 := by
    rcases mul_eq_zero.mp hz with h1 | h1
    · norm_num at h1
    · exact h1
  have hcne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hdiff := binomial_norm_sq_diff ((m : ℝ) + 1) hcne z
  have hcastc : (((m : ℝ) + 1 : ℝ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  rw [hcastc] at hdiff
  have hrhsne : (-4 * z.im / ((m : ℝ) + 1)) ≠ 0 := by
    apply div_ne_zero
    · intro hcontra; apply him; linarith
    · exact hcne
  have hnormsqne : ‖1 + I * z / ((m : ℂ) + 1)‖ ^ 2 - ‖1 - I * z / ((m : ℂ) + 1)‖ ^ 2 ≠ 0 := by
    rw [hdiff]; exact hrhsne
  have hnormne : ‖1 + I * z / ((m : ℂ) + 1)‖ ^ 2 ≠ ‖1 - I * z / ((m : ℂ) + 1)‖ ^ 2 :=
    fun heq => hnormsqne (by rw [heq]; ring)
  have hnormne' : ‖1 + I * z / ((m : ℂ) + 1)‖ ≠ ‖1 - I * z / ((m : ℂ) + 1)‖ := by
    intro heq; apply hnormne; rw [heq]
  have hpowne : ‖(1 + I * z / ((m : ℂ) + 1)) ^ (m + 1)‖ ≠ ‖(1 - I * z / ((m : ℂ) + 1)) ^ (m + 1)‖ := by
    rw [norm_pow, norm_pow]
    intro heq
    apply hnormne'
    rcases lt_trichotomy ‖1 + I * z / ((m : ℂ) + 1)‖ ‖1 - I * z / ((m : ℂ) + 1)‖ with hlt | heq2 | hgt
    · exfalso
      have hcontra := pow_lt_pow_left₀ hlt (norm_nonneg _) (show m + 1 ≠ 0 by omega)
      linarith [heq, hcontra]
    · exact heq2
    · exfalso
      have hcontra := pow_lt_pow_left₀ hgt (norm_nonneg _) (show m + 1 ≠ 0 by omega)
      linarith [heq, hcontra]
  apply hpowne
  have heqneg : (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) = -(1 - I * z / ((m : ℂ) + 1)) ^ (m + 1) :=
    eq_neg_of_add_eq_zero_left hsum0
  rw [heqneg, norm_neg]

/-- Off the real axis the two `(m+1)`-th powers have different moduli, so their difference is nonzero. -/
theorem sinPoly_roots_real (m : ℕ) (z : ℂ) (hz : (sinPoly m).eval z = 0) : z.im = 0 := by
  by_contra him
  rw [eval_sinPoly] at hz
  have hicne : (1 / (2 * I) : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero]
  have hdiff0 : (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) - (1 - I * z / ((m : ℂ) + 1)) ^ (m + 1) = 0 := by
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact absurd h1 hicne
    · exact h1
  have hcne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hdiff := binomial_norm_sq_diff ((m : ℝ) + 1) hcne z
  have hcastc : (((m : ℝ) + 1 : ℝ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  rw [hcastc] at hdiff
  have hrhsne : (-4 * z.im / ((m : ℝ) + 1)) ≠ 0 := by
    apply div_ne_zero
    · intro hcontra; apply him; linarith
    · exact hcne
  have hnormsqne : ‖1 + I * z / ((m : ℂ) + 1)‖ ^ 2 - ‖1 - I * z / ((m : ℂ) + 1)‖ ^ 2 ≠ 0 := by
    rw [hdiff]; exact hrhsne
  have hnormne : ‖1 + I * z / ((m : ℂ) + 1)‖ ^ 2 ≠ ‖1 - I * z / ((m : ℂ) + 1)‖ ^ 2 :=
    fun heq => hnormsqne (by rw [heq]; ring)
  have hnormne' : ‖1 + I * z / ((m : ℂ) + 1)‖ ≠ ‖1 - I * z / ((m : ℂ) + 1)‖ := by
    intro heq; apply hnormne; rw [heq]
  have hpowne : ‖(1 + I * z / ((m : ℂ) + 1)) ^ (m + 1)‖ ≠ ‖(1 - I * z / ((m : ℂ) + 1)) ^ (m + 1)‖ := by
    rw [norm_pow, norm_pow]
    intro heq
    apply hnormne'
    rcases lt_trichotomy ‖1 + I * z / ((m : ℂ) + 1)‖ ‖1 - I * z / ((m : ℂ) + 1)‖ with hlt | heq2 | hgt
    · exfalso
      have hcontra := pow_lt_pow_left₀ hlt (norm_nonneg _) (show m + 1 ≠ 0 by omega)
      linarith [heq, hcontra]
    · exact heq2
    · exfalso
      have hcontra := pow_lt_pow_left₀ hgt (norm_nonneg _) (show m + 1 ≠ 0 by omega)
      linarith [heq, hcontra]
  apply hpowne
  have heqeq : (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) = (1 - I * z / ((m : ℂ) + 1)) ^ (m + 1) :=
    sub_eq_zero.mp hdiff0
  rw [heqeq]

/-- `(1 + w/(m+1))^(m+1) → e^w` locally uniformly on `ℂ` (the complex-coefficient form of the
technique in `stripApprox_exp_linear`). -/
theorem tendstoLocallyUniformly_one_add_div_pow_exp :
    TendstoLocallyUniformly (fun (m : ℕ) (w : ℂ) => (1 + w / ((m : ℂ) + 1)) ^ (m + 1)) Complex.exp atTop :=
  tendsto_one_add_div_pow_exp_locally_uniform_aux

theorem tendsto_cosPoly_cos :
    TendstoLocallyUniformly (fun m (z : ℂ) => (cosPoly m).eval z) Complex.cos atTop := by
  have h1 := tendstoLocallyUniformly_one_add_div_pow_exp.comp (fun z : ℂ => I * z) (by fun_prop)
  have h2 := tendstoLocallyUniformly_one_add_div_pow_exp.comp (fun z : ℂ => -I * z) (by fun_prop)
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h1 h2 ⊢
  intro K hK
  have h1' := h1 K hK
  have h2' := h2 K hK
  rw [Metric.tendstoUniformlyOn_iff] at h1' h2' ⊢
  intro ε hε
  have hev1 := h1' ε hε
  have hev2 := h2' ε hε
  filter_upwards [hev1, hev2] with m hm1 hm2
  intro z hzK
  have e1 := hm1 z hzK
  have e2 := hm2 z hzK
  simp only [Function.comp_apply] at e1 e2
  simp only [dist_eq_norm] at e1 e2
  rw [dist_eq_norm, eval_cosPoly]
  have hcos : Complex.cos z = (Complex.exp (I * z) + Complex.exp (-I * z)) / 2 := by
    have h2c := Complex.two_cos z
    ring_nf at h2c ⊢
    linear_combination h2c / 2
  rw [hcos]
  have hB : (1 : ℂ) - I * z / ((m : ℂ) + 1) = 1 + -I * z / ((m : ℂ) + 1) := by ring
  rw [hB]
  have hfactor : (Complex.exp (I * z) + Complex.exp (-I * z)) / 2
      - 1 / 2 * ((1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) + (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1))
      = (1 / 2 : ℂ) * ((Complex.exp (I * z) - (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1))
        + (Complex.exp (-I * z) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1))) := by ring
  rw [hfactor, norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  calc (1 / 2 : ℝ) * ‖(Complex.exp (I * z) - (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1))
        + (Complex.exp (-I * z) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1))‖
      ≤ (1 / 2 : ℝ) * (‖Complex.exp (I * z) - (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1)‖
        + ‖Complex.exp (-I * z) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1)‖) := by
        apply mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ < (1 / 2 : ℝ) * (ε + ε) := by
        apply mul_lt_mul_of_pos_left _ (by norm_num)
        linarith [e1, e2]
    _ = ε := by ring

theorem tendsto_sinPoly_sin :
    TendstoLocallyUniformly (fun m (z : ℂ) => (sinPoly m).eval z) Complex.sin atTop := by
  have h1 := tendstoLocallyUniformly_one_add_div_pow_exp.comp (fun z : ℂ => I * z) (by fun_prop)
  have h2 := tendstoLocallyUniformly_one_add_div_pow_exp.comp (fun z : ℂ => -I * z) (by fun_prop)
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h1 h2 ⊢
  intro K hK
  have h1' := h1 K hK
  have h2' := h2 K hK
  rw [Metric.tendstoUniformlyOn_iff] at h1' h2' ⊢
  intro ε hε
  have hev1 := h1' ε hε
  have hev2 := h2' ε hε
  filter_upwards [hev1, hev2] with m hm1 hm2
  intro z hzK
  have e1 := hm1 z hzK
  have e2 := hm2 z hzK
  simp only [Function.comp_apply] at e1 e2
  simp only [dist_eq_norm] at e1 e2
  rw [dist_eq_norm, eval_sinPoly]
  have hsin : Complex.sin z = (Complex.exp (I * z) - Complex.exp (-I * z)) / (2 * I) := by
    have hkey : (2 : ℂ) * I * Complex.sin z = Complex.exp (z * I) - Complex.exp (-z * I) := by
      have h2s := Complex.two_sin z
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination I * h2s + (Complex.exp (-z * I) - Complex.exp (z * I)) * hI2
    rw [eq_div_iff (by simp [Complex.I_ne_zero] : (2 * I : ℂ) ≠ 0)]
    have hcomm1 : z * I = I * z := by ring
    have hcomm2 : -z * I = -I * z := by ring
    rw [hcomm1, hcomm2] at hkey
    linear_combination hkey
  rw [hsin]
  have hB : (1 : ℂ) - I * z / ((m : ℂ) + 1) = 1 + -I * z / ((m : ℂ) + 1) := by ring
  rw [hB]
  have h2Ine0 : (2 * I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hfactor : (Complex.exp (I * z) - Complex.exp (-I * z)) / (2 * I)
      - 1 / (2 * I) * ((1 + I * z / ((m : ℂ) + 1)) ^ (m + 1) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1))
      = (1 / (2 * I) : ℂ) * ((Complex.exp (I * z) - (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1))
        - (Complex.exp (-I * z) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1))) := by
    field_simp
    ring
  rw [hfactor, norm_mul]
  have h12 : ‖(1 / (2 * I) : ℂ)‖ = 1 / 2 := by
    rw [norm_div]
    norm_num
  rw [h12]
  calc (1 / 2 : ℝ) * ‖(Complex.exp (I * z) - (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1))
        - (Complex.exp (-I * z) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1))‖
      ≤ (1 / 2 : ℝ) * (‖Complex.exp (I * z) - (1 + I * z / ((m : ℂ) + 1)) ^ (m + 1)‖
        + ‖Complex.exp (-I * z) - (1 + -I * z / ((m : ℂ) + 1)) ^ (m + 1)‖) := by
        apply mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ < (1 / 2 : ℝ) * (ε + ε) := by
        apply mul_lt_mul_of_pos_left _ (by norm_num)
        linarith [e1, e2]
    _ = ε := by ring

/-- **`cos` is in the class** — the transform of the Ising site measure `½(δ₁ + δ₋₁)`. -/
theorem realRootedApprox_cos : RealRootedApprox Complex.cos :=
  ⟨cosPoly, cosPoly_roots_real, tendsto_cosPoly_cos⟩

/-- **`sin` is in the class.** -/
theorem realRootedApprox_sin : RealRootedApprox Complex.sin :=
  ⟨sinPoly, sinPoly_roots_real, tendsto_sinPoly_sin⟩

/-! ## 3. The genus-1 canonical form `e^{−Bz²} ∏ (1 − z²/y_k²)` -/

/-- The `n`-th partial product of the canonical form. -/
def canonicalPartial (B : ℝ) (y : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(B : ℂ) * z ^ 2) * ∏ k ∈ Finset.range n, (1 - z ^ 2 / ((y k : ℂ)) ^ 2)

/-- Each factor `1 − z²/y²` (real `y ≠ 0`) is a real polynomial with the real roots `±y`. -/
theorem stripApprox_pair_sq_factor (y : ℝ) (hy : y ≠ 0) :
    StripApprox 0 (fun z => 1 - z ^ 2 / ((y : ℂ)) ^ 2) := by
  set P : ℝ[X] := 1 - C (1 / y ^ 2) * X ^ 2 with hPdef
  have haeval : ∀ z : ℂ, aeval z P = 1 - z ^ 2 / ((y : ℂ)) ^ 2 := by
    intro z
    rw [hPdef]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, aeval_one, Complex.coe_algebraMap]
    push_cast
    field_simp
  have hP : ∀ z : ℂ, aeval z P = 0 → |z.im| ≤ 0 := by
    intro z hz
    rw [haeval z] at hz
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    have hz2 : z ^ 2 = (y : ℂ) ^ 2 := by
      have h1 : z ^ 2 / (y : ℂ) ^ 2 = 1 := by linear_combination -hz
      field_simp at h1
      linear_combination h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with h1 | h1 <;> simp [h1]
  have h1 : StripApprox 0 (fun z => aeval z P) := stripApprox_of_poly 0 P hP
  have heq : (fun z : ℂ => aeval z P) = fun z => 1 - z ^ 2 / ((y : ℂ)) ^ 2 := funext haeval
  rwa [heq] at h1

/-- The partial products of the canonical form are in `StripApprox 0` (`B ≥ 0`, all `y_k ≠ 0`). -/
theorem stripApprox_canonicalPartial (B : ℝ) (hB : 0 ≤ B) (y : ℕ → ℝ) (hy : ∀ k, y k ≠ 0) (n : ℕ) :
    StripApprox 0 (canonicalPartial B y n) := by
  unfold canonicalPartial
  exact stripApprox_mul (stripApprox_exp_neg_sq B hB)
    (stripApprox_finset_prod le_rfl (Finset.range n) (fun k z => 1 - z ^ 2 / ((y k : ℂ)) ^ 2)
      (fun k _ => stripApprox_pair_sq_factor (y k) (hy k)))

/-- **Lieb–Sokal 3.4 / Newman–Wu Prop. 13, the "⇐" half**: a locally uniform limit of the partial
products of a canonical form with `B ≥ 0` is in the class. -/
theorem realRootedApprox_of_canonical (B : ℝ) (hB : 0 ≤ B) (y : ℕ → ℝ) (hy : ∀ k, y k ≠ 0)
    {f : ℂ → ℂ} (hf : TendstoLocallyUniformly (canonicalPartial B y) f atTop) :
    RealRootedApprox f :=
  realRootedApprox_of_stripApprox_zero
    (stripApprox_of_tendstoLocallyUniformly (fun n => stripApprox_canonicalPartial B hB y hy n) hf)

/-! ## 4. Rodgers–Tao (14)–(15): the flow backward in `t` is a real Gaussian average -/

/-- The heat kernel `G_s(y) = (4πs)^{−1/2} e^{−y²/(4s)}`. -/
def gaussKernel (s : ℝ) (y : ℝ) : ℝ := (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(y ^ 2) / (4 * s))

/-- `∫ G_s(y) cos(uy) dy = e^{−su²}` for `s > 0` (real part of Mathlib's
`integral_cexp_neg_mul_sq_add_real_mul_I` with `b = 1/(4s)`, `c = u`). -/
theorem integral_gaussKernel_cos (s : ℝ) (hs : 0 < s) (u : ℝ) :
    ∫ y : ℝ, gaussKernel s y * Real.cos (u * y) = Real.exp (-(s * u ^ 2)) := by
  set β : ℝ := 1 / (4 * s) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  set f : ℝ → ℂ := fun y => ((gaussKernel s y : ℝ) : ℂ) * Complex.exp (I * (u : ℂ) * y) with hfdef
  have hgkeq : ∀ y : ℝ, ((gaussKernel s y : ℝ) : ℂ) = ((Real.sqrt (4 * Real.pi * s))⁻¹ : ℂ) *
      Complex.exp (-(β : ℂ) * (y : ℂ) ^ 2) := by
    intro y
    rw [gaussKernel]
    push_cast
    congr 2
    rw [hβdef]
    push_cast
    ring
  have hfeq : f = fun y : ℝ => ((Real.sqrt (4 * Real.pi * s))⁻¹ : ℂ) *
      Complex.exp (-(β : ℂ) * (y : ℂ) ^ 2 + I * (u : ℂ) * y + 0) := by
    funext y
    simp only [hfdef]
    rw [hgkeq, add_zero, Complex.exp_add]
    ring
  have hbC : (0 : ℝ) < ((β : ℂ)).re := by simpa using hβpos
  have hint0 : Integrable (fun y : ℝ => Complex.exp (-(β : ℂ) * (y : ℂ) ^ 2 + I * (u : ℂ) * y + 0)) :=
    integrable_cexp_quadratic hbC (I * (u : ℂ)) 0
  have hint : Integrable f := by
    rw [hfeq]
    exact hint0.const_mul _
  have hval : ∫ y : ℝ, f y = ((Real.exp (-(s * u ^ 2)) : ℝ) : ℂ) := by
    have hcomm : f = fun y : ℝ => ((Real.sqrt (4 * Real.pi * s))⁻¹ : ℂ) *
        (Complex.exp (I * (u : ℂ) * (y : ℂ)) * Complex.exp (-(β : ℂ) * (y : ℂ) ^ 2)) := by
      funext y
      simp only [hfdef, hgkeq]
      ring
    rw [hcomm]
    rw [MeasureTheory.integral_const_mul]
    rw [fourierIntegral_gaussian hbC (u : ℂ)]
    have hpib : (Real.pi / β : ℝ) = 4 * Real.pi * s := by rw [hβdef]; field_simp
    have hcpow : ((Real.pi : ℂ) / (β : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * Real.pi * s) : ℝ) : ℂ) := by
      have h1 : ((Real.pi : ℂ) / (β : ℂ)) = ((Real.pi / β : ℝ) : ℂ) := by push_cast; ring
      rw [h1, hpib, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hcpow]
    have hexpterm : -(u : ℂ) ^ 2 / (4 * (β : ℂ)) = ((-(s * u ^ 2) : ℝ) : ℂ) := by
      rw [hβdef]
      push_cast
      field_simp
    rw [hexpterm, Complex.ofReal_exp]
    have hsqrtne : (Real.sqrt (4 * Real.pi * s) : ℂ) ≠ 0 := by
      have : Real.sqrt (4 * Real.pi * s) ≠ 0 := by positivity
      exact_mod_cast this
    field_simp
  have hre : ∀ y : ℝ, (f y).re = gaussKernel s y * Real.cos (u * y) := by
    intro y
    simp only [hfdef]
    have h1 : I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hkey := integral_coe_re_add_coe_im hint
  rw [hval] at hkey
  have hre_eq : (∫ y : ℝ, (f y).re) = Real.exp (-(s * u ^ 2)) := by
    have h2 := congrArg Complex.re hkey
    simp [integral_complex_ofReal] at h2
    have hcast : (-((s : ℂ) * (u : ℂ) ^ 2)) = ((-(s * u ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.exp_ofReal_re] at h2
    exact h2
  rw [← hre_eq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  exact (hre y).symm

/-- `gaussKernel` is even: it depends on `y` only through `y²`. -/
private theorem gaussKernel_even (s y : ℝ) : gaussKernel s (-y) = gaussKernel s y := by
  unfold gaussKernel; ring_nf

/-- `gaussKernel` is continuous. -/
private theorem gaussKernel_continuous (s : ℝ) : Continuous (gaussKernel s) := by
  unfold gaussKernel; fun_prop

/-- `gaussKernel` is nonnegative. -/
private theorem gaussKernel_nonneg (s y : ℝ) (hs : 0 < s) : 0 ≤ gaussKernel s y := by
  unfold gaussKernel; positivity

/-- `gaussKernel s` is integrable on all of `ℝ` (it is a normalised real Gaussian). -/
private theorem gaussKernel_integrable (s : ℝ) (hs : 0 < s) : Integrable (gaussKernel s) := by
  have hc : 0 < 1 / (4 * s) := by positivity
  have h1 : Integrable (fun y : ℝ => Real.exp (-(1 / (4 * s)) * y ^ 2)) := integrable_exp_neg_mul_sq hc
  have heq : (fun y : ℝ => Real.exp (-(y ^ 2) / (4 * s))) = fun y : ℝ => Real.exp (-(1 / (4 * s)) * y ^ 2) := by
    funext y; congr 1; field_simp
  have h2 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2) / (4 * s))) := by rw [heq]; exact h1
  exact h2.const_mul _

/-- **`cos` is at most exponential in the imaginary part**, re-derived (the copies in
`DeBruijnNewman.lean`/`DeBruijnStrip.lean`/`DeBruijnGeneral.lean` are `private`, file-scoped). -/
private theorem norm_cos_le_aux (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.cos w = Complex.cosh (w * Complex.I) := (Complex.cosh_mul_I w).symm
  have h2 := Complex.two_cosh (w * Complex.I)
  have heq : Complex.cosh (w * Complex.I)
      = (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [h1, heq]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- `∫ G_s(y) sin(uy) dy = 0` for `s > 0`: `gaussKernel` is even, `sin(u·)` is odd, and the
integral of an odd function against Lebesgue measure (negation-invariant) is `0`. -/
private theorem integral_gaussKernel_sin_zero (s : ℝ) (hs : 0 < s) (u : ℝ) :
    ∫ y : ℝ, gaussKernel s y * Real.sin (u * y) = 0 := by
  set f : ℝ → ℝ := fun y => gaussKernel s y * Real.sin (u * y) with hfdef
  have hodd : ∀ y : ℝ, f (-y) = -f y := by
    intro y
    simp only [hfdef, gaussKernel_even, mul_neg, Real.sin_neg]
  have heq1 : (fun y => f (-y)) = fun y => -f y := funext hodd
  have hinv : Integrable f := by
    have h1 := gaussKernel_integrable s hs
    apply h1.mono' (by fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs]
    have h2 : |Real.sin (u * y)| ≤ 1 := Real.abs_sin_le_one _
    calc |f y| = |gaussKernel s y| * |Real.sin (u * y)| := by rw [hfdef]; exact abs_mul _ _
      _ ≤ |gaussKernel s y| * 1 := by apply mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = gaussKernel s y := by rw [mul_one, abs_of_nonneg (gaussKernel_nonneg s y hs)]
  have hsymm : ∫ y : ℝ, f (-y) = ∫ y : ℝ, f y := MeasureTheory.integral_neg_eq_self f volume
  rw [heq1, MeasureTheory.integral_neg] at hsymm
  linarith [hsymm]

/-- **The super-Gaussian majorant with a linear shift**, re-derived from the public
`integrable_integrand` (the `DeBruijnNewman.integrable_majorant_shift` with this exact bound is
`private`, file-scoped): evaluating `integrable_integrand` at the purely imaginary point
`z' = |a| I` gives `cos(z'u) = cosh(|a|u)`, whose integrability (via `Integrable.re`,
`Integrable.abs`) dominates `e^{au} ≤ 2 cosh(|a|u)`. -/
private theorem m2_integrable (t a : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) (Set.Ioi (0 : ℝ)) := by
  set z' : ℂ := ((|a| : ℝ) : ℂ) * Complex.I with hz'def
  have hint := integrable_integrand t z'
  have heqcos : ∀ u : ℝ, Complex.cos (z' * (u : ℂ)) = ((Real.cosh (|a| * u) : ℝ) : ℂ) := by
    intro u
    rw [hz'def]
    have h1 : ((|a| : ℝ) : ℂ) * Complex.I * (u : ℂ) = (((|a| * u : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hint2 : IntegrableOn (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u) : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
    apply hint.congr_fun _ measurableSet_Ioi
    intro u _
    show ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z' * (u : ℂ))
        = ((Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u) : ℝ) : ℂ)
    rw [heqcos]
    push_cast
    ring
  have hint3 : IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u)) (Set.Ioi (0 : ℝ)) := by
    have h := hint2.re
    have heq2 : (fun u : ℝ => RCLike.re (((Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u) : ℝ) : ℂ)))
        = (fun u : ℝ => Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u)) := by
      funext u; exact Complex.ofReal_re _
    rwa [heq2] at h
  have hint4 : IntegrableOn (fun u : ℝ => |Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u)|) (Set.Ioi (0 : ℝ)) :=
    hint3.abs
  have habseq : ∀ u : ℝ, |Real.exp (t * u ^ 2) * Phi u * Real.cosh (|a| * u)|
      = Real.exp (t * u ^ 2) * |Phi u| * Real.cosh (|a| * u) := by
    intro u
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.cosh_pos _)]
  have hint5 : IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.cosh (|a| * u)) (Set.Ioi (0 : ℝ)) := by
    apply hint4.congr_fun (fun u _ => habseq u) measurableSet_Ioi
  have hint6 := hint5.const_mul (2 : ℝ)
  have hcont : Continuous (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by
    have := polya_smooth.continuous
    fun_prop
  apply hint6.mono' hcont.aestronglyMeasurable
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : (0 : ℝ) < u := hu
  have hle : Real.exp (a * u) ≤ 2 * Real.cosh (|a| * u) := by
    have h1 : Real.exp (a * u) ≤ Real.exp (|a| * u) := by
      apply Real.exp_le_exp.mpr
      calc a * u ≤ |a * u| := le_abs_self _
        _ = |a| * u := by rw [abs_mul, abs_of_pos hu0]
    have h2 : Real.exp (|a| * u) ≤ 2 * Real.cosh (|a| * u) := by
      rw [Real.cosh_eq]
      have := Real.exp_pos (-(|a| * u))
      linarith
    linarith
  have hnn : 0 ≤ Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
      ≤ Real.exp (t * u ^ 2) * |Phi u| * (2 * Real.cosh (|a| * u)) := by
        apply mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.cosh (|a| * u)) := by ring

/-- Almost every point of `ℝ × ℝ` under `volume.prod (volume.restrict (Ioi 0))` has second
coordinate in `Ioi 0` (the restriction carries no mass off it). -/
private theorem ae_snd_pos :
    ∀ᵐ (p : ℝ × ℝ) ∂ ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))), p.2 ∈ Set.Ioi (0 : ℝ) := by
  rw [MeasureTheory.ae_iff]
  have heq : {p : ℝ × ℝ | ¬ p.2 ∈ Set.Ioi (0 : ℝ)} = Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    ext p; simp
  rw [heq, MeasureTheory.Measure.prod_prod]
  have h2 : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic (0 : ℝ)) = 0 := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic]
    have h3 : Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ := by ext x; simp
    rw [h3]; simp
  rw [h2]; ring

/-- **The Fubini integrability**: the joint `(y,u)`-integrand for the Gaussian-average identity is
dominated (in norm) by the PRODUCT of `|gaussKernel(t−t')(y)|` (integrable in `y`, `gaussKernel_integrable`)
and `e^{tu²}|Φ(u)|e^{|Im z|u}` (integrable in `u` on `Ioi 0`, `m2_integrable`), via `‖cos((z+y)u)‖ ≤
e^{|Im z|u}` (`norm_cos_le_aux`, using `Im(z+y) = Im z` for real `y`). `Integrable.mul_prod` then
gives integrability on the product measure. -/
private theorem fubini_integrable (t' t : ℝ) (h : t' < t) (z : ℂ) :
    Integrable (Function.uncurry (fun y u : ℝ =>
      ((gaussKernel (t - t') y : ℝ) : ℂ) * (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + y) * u))))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hst : 0 < t - t' := by linarith
  set m1 : ℝ → ℝ := fun y => |gaussKernel (t - t') y| with hm1def
  set m2 : ℝ → ℝ := fun u => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (|z.im| * u) with hm2def
  have hm1 : Integrable m1 := (gaussKernel_integrable (t - t') hst).abs
  have hm2 : Integrable m2 (volume.restrict (Set.Ioi (0 : ℝ))) := m2_integrable t |z.im|
  have hM := hm1.mul_prod hm2
  set M : ℝ × ℝ → ℝ := fun p => m1 p.1 * m2 p.2 with hMdef
  have hcont : Continuous (Function.uncurry (fun y u : ℝ =>
      ((gaussKernel (t - t') y : ℝ) : ℂ) * (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + y) * u)))) := by
    have hgc := gaussKernel_continuous (t - t')
    have hps := polya_smooth.continuous
    fun_prop
  apply hM.mono' hcont.aestronglyMeasurable
  filter_upwards [ae_snd_pos] with p hp
  obtain ⟨y, u⟩ := p
  have hu0 : (0 : ℝ) < u := hp
  show ‖((gaussKernel (t - t') y : ℝ) : ℂ) * (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + y) * u))‖
      ≤ M (y, u)
  rw [hMdef]
  simp only [hm1def, hm2def]
  rw [norm_mul, norm_mul]
  have h1 : ‖((gaussKernel (t - t') y : ℝ) : ℂ)‖ = |gaussKernel (t - t') y| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)‖ = Real.exp (t * u ^ 2) * |Phi u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h3 : ‖Complex.cos ((z + y) * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_aux ((z + y) * (u : ℂ))
    have him : ((z + (y : ℂ)) * (u : ℂ)).im = z.im * u := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him] at hb
    rwa [abs_mul, abs_of_nonneg hu0.le] at hb
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Complex integrability of `gaussKernel(y)·F(uy)` for `F ∈ {cos, sin}`, bounded by
`|gaussKernel(y)|` since `‖F‖ ≤ 1` on the real axis (`norm_cos_le_aux`, and its `sin` analogue,
re-derived inline). -/
private theorem gk_wave_integrable (s : ℝ) (hs : 0 < s) (u : ℝ) (F : ℂ → ℂ)
    (hF : F = Complex.cos ∨ F = Complex.sin) :
    Integrable (fun y : ℝ => ((gaussKernel s y : ℝ) : ℂ) * F ((u : ℂ) * (y : ℂ))) := by
  have h1 := gaussKernel_integrable s hs
  apply h1.mono' (by rcases hF with h | h <;> subst h <;> fun_prop)
  filter_upwards with y
  rw [norm_mul]
  have h2 : ‖((gaussKernel s y : ℝ) : ℂ)‖ = |gaussKernel s y| := Complex.norm_real _
  have h3 : ‖F ((u : ℂ) * (y : ℂ))‖ ≤ 1 := by
    rcases hF with h | h <;> subst h
    · have hb := norm_cos_le_aux ((u : ℂ) * (y : ℂ))
      have him : ((u : ℂ) * (y : ℂ)).im = 0 := by simp [Complex.mul_im]
      rw [him] at hb; simpa using hb
    · have hb : ‖Complex.sin ((u : ℂ) * (y : ℂ))‖ ≤ Real.exp |((u : ℂ) * (y : ℂ)).im| := by
        have h1 : Complex.sin ((u : ℂ) * (y : ℂ)) * Complex.I
            = Complex.sinh (((u : ℂ) * (y : ℂ)) * Complex.I) := (Complex.sinh_mul_I _).symm
        have hnorm1 : ‖Complex.sin ((u : ℂ) * (y : ℂ))‖ = ‖Complex.sinh (((u : ℂ) * (y : ℂ)) * Complex.I)‖ := by
          rw [← h1, norm_mul, Complex.norm_I, mul_one]
        rw [hnorm1]
        have h2 := Complex.two_sinh (((u : ℂ) * (y : ℂ)) * Complex.I)
        have heq : Complex.sinh (((u : ℂ) * (y : ℂ)) * Complex.I)
            = (Complex.exp (((u : ℂ) * (y : ℂ)) * Complex.I)
                - Complex.exp (-(((u : ℂ) * (y : ℂ)) * Complex.I))) / 2 := by
          rw [eq_div_iff (two_ne_zero)]
          linear_combination h2
        rw [heq]
        have htri : ‖(Complex.exp (((u : ℂ) * (y : ℂ)) * Complex.I)
              - Complex.exp (-(((u : ℂ) * (y : ℂ)) * Complex.I))) / 2‖
            ≤ (‖Complex.exp (((u : ℂ) * (y : ℂ)) * Complex.I)‖
                + ‖Complex.exp (-(((u : ℂ) * (y : ℂ)) * Complex.I))‖) / 2 := by
          rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
          apply div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        refine htri.trans ?_
        rw [Complex.norm_exp, Complex.norm_exp]
        have hre1 : (((u : ℂ) * (y : ℂ)) * Complex.I).re = -((u : ℂ) * (y : ℂ)).im := Complex.mul_I_re _
        have hre2 : (-(((u : ℂ) * (y : ℂ)) * Complex.I)).re = ((u : ℂ) * (y : ℂ)).im := by
          rw [Complex.neg_re, hre1]; ring
        rw [hre1, hre2]
        have hb1 : Real.exp (-((u : ℂ) * (y : ℂ)).im) ≤ Real.exp |((u : ℂ) * (y : ℂ)).im| :=
          Real.exp_le_exp.mpr (neg_le_abs _)
        have hb2 : Real.exp ((u : ℂ) * (y : ℂ)).im ≤ Real.exp |((u : ℂ) * (y : ℂ)).im| :=
          Real.exp_le_exp.mpr (le_abs_self _)
        linarith
      have him : ((u : ℂ) * (y : ℂ)).im = 0 := by simp [Complex.mul_im]
      rw [him] at hb; simpa using hb
  rw [h2, abs_of_nonneg (gaussKernel_nonneg s y hs)]
  calc gaussKernel s y * ‖F ((u : ℂ) * (y : ℂ))‖ ≤ gaussKernel s y * 1 :=
        mul_le_mul_of_nonneg_left h3 (gaussKernel_nonneg s y hs)
    _ = gaussKernel s y := by ring

/-- **The `y`-integral of the shifted kernel.** `∫ G_{t−t'}(y) cos((z+y)u) dy = cos(zu)e^{−(t−t')u²}`:
expand `cos((z+y)u) = cos(zu)cos(yu) − sin(zu)sin(yu)` (`Complex.cos_add`), integrate each piece
(`integral_gaussKernel_cos`, `integral_gaussKernel_sin_zero`), and recombine. -/
private theorem key_y_integral (t' t : ℝ) (h : t' < t) (z : ℂ) (u : ℝ) :
    ∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u)
      = Complex.cos (z * u) * ((Real.exp (-((t - t') * u ^ 2)) : ℝ) : ℂ) := by
  have hst : 0 < t - t' := by linarith
  have hcosadd : ∀ y : ℝ, Complex.cos ((z + (y : ℂ)) * u) =
      Complex.cos (z * u) * Complex.cos ((u : ℂ) * (y : ℂ)) - Complex.sin (z * u) * Complex.sin ((u : ℂ) * (y : ℂ)) := by
    intro y
    rw [show (z + (y : ℂ)) * (u : ℂ) = z * u + (u : ℂ) * (y : ℂ) by ring, Complex.cos_add]
  have hrw : (fun y : ℝ => ((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u))
      = fun y : ℝ => Complex.cos (z * u) * (((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.cos ((u : ℂ) * (y : ℂ)))
        - Complex.sin (z * u) * (((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.sin ((u : ℂ) * (y : ℂ))) := by
    funext y
    rw [hcosadd y]
    ring
  rw [hrw]
  rw [MeasureTheory.integral_sub
    ((gk_wave_integrable (t - t') hst u Complex.cos (Or.inl rfl)).const_mul _)
    ((gk_wave_integrable (t - t') hst u Complex.sin (Or.inr rfl)).const_mul _)]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hI1 : ∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.cos ((u : ℂ) * (y : ℂ))
      = ((Real.exp (-((t - t') * u ^ 2)) : ℝ) : ℂ) := by
    have heq : (fun y : ℝ => ((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.cos ((u : ℂ) * (y : ℂ)))
        = fun y : ℝ => ((gaussKernel (t - t') y * Real.cos (u * y) : ℝ) : ℂ) := by
      funext y
      rw [show ((u : ℂ) * (y : ℂ)) = ((u * y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
      push_cast
      ring
    rw [heq, integral_complex_ofReal, integral_gaussKernel_cos (t - t') hst u]
  have hI2 : ∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.sin ((u : ℂ) * (y : ℂ)) = 0 := by
    have heq : (fun y : ℝ => ((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.sin ((u : ℂ) * (y : ℂ)))
        = fun y : ℝ => ((gaussKernel (t - t') y * Real.sin (u * y) : ℝ) : ℂ) := by
      funext y
      rw [show ((u : ℂ) * (y : ℂ)) = ((u * y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
      push_cast
      ring
    rw [heq, integral_complex_ofReal, integral_gaussKernel_sin_zero (t - t') hst u]
    norm_num
  rw [hI1, hI2]
  ring

/-- **The Gaussian-average identity.** For `t' < t`,
`H t' z = ∫ G_{t−t'}(y) · H t (z + y) dy`: insert `e^{−(t−t')u²} = ∫ G(y) cos(uy) dy`, use
`cos(zu)cos(yu) = ½[cos((z+y)u) + cos((z−y)u)]`, Fubini (`integrable_integrand` for the `u`-side),
and the evenness of `G`. -/
theorem H_eq_gaussian_avg (t' t : ℝ) (h : t' < t) (z : ℂ) :
    H t' z = ∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) * H t (z + (y : ℂ)) := by
  have hstepB : (∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) * H t (z + (y : ℂ)))
      = ∫ y : ℝ, ∫ u in Set.Ioi (0 : ℝ), ((gaussKernel (t - t') y : ℝ) : ℂ) *
          (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    show ((gaussKernel (t - t') y : ℝ) : ℂ) * H t (z + (y : ℂ)) = _
    unfold H
    rw [MeasureTheory.integral_const_mul]
  rw [hstepB]
  rw [MeasureTheory.integral_integral_swap (fubini_integrable t' t h z)]
  have hstepDF : ∀ u : ℝ, (∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) *
        (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u)))
      = ((Real.exp (t' * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u) := by
    intro u
    have hrw : (fun y : ℝ => ((gaussKernel (t - t') y : ℝ) : ℂ) *
        (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u)))
        = fun y : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) *
            (((gaussKernel (t - t') y : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u)) := by
      funext y; ring
    rw [hrw, MeasureTheory.integral_const_mul, key_y_integral t' t h z u]
    have hexp : Real.exp (t * u ^ 2) * Real.exp (-((t - t') * u ^ 2)) = Real.exp (t' * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have heqR : Real.exp (t * u ^ 2) * Phi u * Real.exp (-((t - t') * u ^ 2)) = Real.exp (t' * u ^ 2) * Phi u := by
      rw [show Real.exp (t * u ^ 2) * Phi u * Real.exp (-((t - t') * u ^ 2))
          = (Real.exp (t * u ^ 2) * Real.exp (-((t - t') * u ^ 2))) * Phi u by ring, hexp]
    have heq : ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * ((Real.exp (-((t - t') * u ^ 2)) : ℝ) : ℂ)
        = ((Real.exp (t' * u ^ 2) * Phi u : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, heqR]
    calc ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)
          * (Complex.cos (z * u) * ((Real.exp (-((t - t') * u ^ 2)) : ℝ) : ℂ))
        = (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * ((Real.exp (-((t - t') * u ^ 2)) : ℝ) : ℂ))
          * Complex.cos (z * u) := by ring
      _ = ((Real.exp (t' * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u) := by rw [heq]
  have hcongr : (Set.EqOn (fun u : ℝ => (∫ y : ℝ, ((gaussKernel (t - t') y : ℝ) : ℂ) *
        (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((z + (y : ℂ)) * u))))
      (fun u : ℝ => ((Real.exp (t' * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) (Set.Ioi (0 : ℝ))) :=
    fun u _ => hstepDF u
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  rfl

/-- The specialisation `t = 0`: every negative time is a Gaussian average of `H 0`. -/
theorem H_neg_eq_gaussian_avg (s : ℝ) (hs : 0 < s) (z : ℂ) :
    H (-s) z = ∫ y : ℝ, ((gaussKernel s y : ℝ) : ℂ) * H 0 (z + (y : ℂ)) := by
  have h := H_eq_gaussian_avg (-s) 0 (by linarith) z
  have heq : (0 : ℝ) - (-s) = s := by ring
  rwa [heq] at h

end

end RHClose.CanonicalForm
