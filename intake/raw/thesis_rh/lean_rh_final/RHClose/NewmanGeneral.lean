/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.NewmanMonotone
import RHClose.DeBruijnGeneral
import RHClose.LambdaClass

/-!
# RHClose.NewmanGeneral — Newman's monotonicity for every super-Gaussian kernel, and the general
de Bruijn–Newman constant `Λ_DN(K)` on the approximation class (skeleton, 2026-09-06)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## What this file lands

The brick named by the Newman–Wu 2020 note (`Refs/papers/newmanwu2020.md` §5, item 1): lift
`RHClose/NewmanMonotone.lean` from `Φ` to every `SuperGaussian K`, exactly as
`RHClose/DeBruijnGeneral.lean` lifted `RHClose/DeBruijnStrip.lean`. The argument is unchanged:
the Trotter approximants `Kstep K c₀ c n m z = ∫ (1 + cu²/n)^m e^{c₀u²} K(u) cos(zu) du` step by
`f ↦ f − (c/n) f''` (`Kstep_succ`), each step preserves `RealRootedApprox`
(`NewmanMonotone.realRootedApprox_sub_deriv2`, already generic in `f`), the diagonal `m = n`
converges locally uniformly to `transform (heat (c₀ + c) K)` (`(1 + x/n)^n ≤ e^x`, dominated
convergence against the super-Gaussian majorant), and the class is closed under locally uniform
limits (`NewmanMonotone.realRootedApprox_of_tendstoLocallyUniformly`, generic). Result:

* `newmanMonotone_approx_general : SuperGaussian K → c₀ ≤ c →
     RealRootedApprox (transform (heat c₀ K)) → RealRootedApprox (transform (heat c K))`.

With it the general constant `LambdaDN K := sInf {c | RealRootedApprox (transform (heat c K))}`
(Newman–Wu's `Λ_DN(ρ)` for densities, on the approximation class) is upward-closed, bounded by
de Bruijn's Theorem 13 from any strip bound (`mem_approxTimesK_of_strip`), and at `K = Φ` it IS
`LambdaClass.Lambda'` (`lambdaDN_Phi`), so `RH ↔ LambdaDN Φ ≤ 0` with no citation.

Degenerate cases (checked before dispatch): `n = 0` makes `c u²/n = 0` in Lean, so `Kstep K c₀ c 0 m =
transform (heat c₀ K)` for every `m` — the statements needing the step carry `0 < n` as in the model;
`c = 0` makes every approximant the transform itself; `c₀ = c` is trivial; `K = 0` makes both sides
`RealRootedApprox 0`, which holds (nonzero constants `1/(k+1)` converge to `0`). The `sInf` junk value
on a set unbounded below is why `lambdaDN_le_of_strip` carries `BddBelow`, while `lambdaDN_Phi_le_eighth`
does not (`0 ≤ 1/8` covers the junk case, as in `LambdaClass.lambda'_le_eighth`).

## Corpus files this file stands on

`RHClose/NewmanMonotone.lean` (THE MODEL — mirror `Hstep`, `Hstep_zero`, `Hstep_integrable`,
`Hstep_differentiable`, `deriv_deriv_Hstep`, `Hstep_succ`, `realRootedApprox_Hstep`, `tendsto_Hstep_diag`,
`newmanMonotone_approx` line by line with `Phi ↦ K`, `Real.exp (t₀ u²) * Phi u ↦ heat c₀ K u`; reuse
`realRootedApprox_sub_deriv2` and `realRootedApprox_of_tendstoLocallyUniformly` as they are),
`RHClose/DeBruijnGeneral.lean` (`SuperGaussian`, `transform`, `heat`, `heat_integrable`,
`transform_heat_differentiable`, `Kcosh`, `tendsto_Kcosh_diag` — its super-Gaussian majorant technique
replaces `DeBruijnNewman.integrable_majorant`; `realRootedApprox_of_deBruijn_thm13`, `phi_superGaussian`,
`H_eq_transform_heat_Phi`), `RHClose/LambdaClass.lean` (`ApproxTimes`, `Lambda'`, `approxTimes_upward`,
`lambda'_le_eighth`, `rh_iff_lambda'_nonpos`), Mathlib `Analysis/Calculus/ParametricIntegral.lean`
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), `MeasureTheory/Integral/DominatedConvergence.lean`,
`Analysis/Complex/LocallyUniformLimit.lean`, `Order/ConditionallyCompleteLattice` (`csInf_le`).

Every statement below is a `sorry` for the filler except the trivial ones marked proved. The two
absolute rules: (i) no statement is weakened or changed — if one is false, leave its `sorry`, prove the
corrected version as a NEW theorem, and report; (ii) `#print axioms` on every public theorem must be the trio.
-/

namespace RHClose.NewmanGeneral

open Complex Filter Topology MeasureTheory Polynomial
open RiemannHypothesis.PolyaKernel RHClose.DeBruijnNewman RHClose.LaguerrePolya RHClose.NewmanMonotone
  RHClose.DeBruijnGeneral RHClose.LambdaClass RHClose.WaveDoor RHClose.StripApproxAlgebra

noncomputable section

/-! ## 1. The Trotter approximants for a general kernel -/

/-- `Kstep K c₀ c n m z = ∫_{u>0} (1 + cu²/n)^m e^{c₀u²} K(u) cos(zu) du` (mirror of `NewmanMonotone.Hstep`). -/
def Kstep (K : ℝ → ℝ) (c₀ c : ℝ) (n m : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ) * Complex.cos (z * u)

theorem Kstep_zero (K : ℝ → ℝ) (c₀ c : ℝ) (n : ℕ) : Kstep K c₀ c n 0 = transform (heat c₀ K) := by
  funext z
  unfold Kstep transform
  congr 1
  funext u
  simp

/-- **`cos` is at most exponential in the imaginary part**, re-derived (the copies in
`NewmanMonotone.lean`/`DeBruijnGeneral.lean` are `private`, file-scoped). -/
private theorem norm_cos_le_local (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.cos w = Complex.cosh (w * Complex.I) := (Complex.cosh_mul_I w).symm
  have h2 := Complex.two_cosh (w * Complex.I)
  have heq : Complex.cosh (w * Complex.I)
      = (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [h1, heq]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- **`sin` is at most exponential in the imaginary part**, re-derived. Same route via
`Complex.sinh_mul_I`. -/
private theorem norm_sin_le_local (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.sin w * Complex.I = Complex.sinh (w * Complex.I) :=
    (Complex.sinh_mul_I w).symm
  have hnorm1 : ‖Complex.sin w‖ = ‖Complex.sinh (w * Complex.I)‖ := by
    rw [← h1, norm_mul, Complex.norm_I, mul_one]
  rw [hnorm1]
  have h2 := Complex.two_sinh (w * Complex.I)
  have heq : Complex.sinh (w * Complex.I)
      = (Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [heq]
  have htri : ‖(Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- `|1+x| ≤ e^{|x|}` for every real `x`, re-derived (the copy in `NewmanMonotone.lean` is
`private`). -/
private theorem abs_one_add_le_exp_abs (x : ℝ) : |1 + x| ≤ Real.exp |x| := by
  by_cases h : 0 ≤ 1 + x
  · calc |1 + x| = 1 + x := abs_of_nonneg h
      _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      _ ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  · push_neg at h
    have hxneg : x < 0 := by linarith
    calc |1 + x| = -(1 + x) := abs_of_neg h
      _ ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      _ = Real.exp |x| := by rw [abs_of_neg hxneg]

/-- **The Trotter weight is dominated by a Gaussian**, re-derived (mirror of
`NewmanMonotone.Hstep_weight_abs_le`, `private` there, generic in the base kernel here). -/
private theorem Kstep_weight_abs_le (c : ℝ) (n m : ℕ) (u : ℝ) :
    |1 + c * u ^ 2 / n| ^ m ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) := by
  have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have habs_eq : |c * u ^ 2 / n| = |c| * u ^ 2 / n := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), hnabs]
  have hbase : |1 + c * u ^ 2 / n| ≤ Real.exp (|c| * u ^ 2 / n) := by
    have hb := abs_one_add_le_exp_abs (c * u ^ 2 / n)
    rwa [habs_eq] at hb
  calc |1 + c * u ^ 2 / n| ^ m ≤ (Real.exp (|c| * u ^ 2 / n)) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) hbase m
    _ = Real.exp ((m : ℝ) * (|c| * u ^ 2 / n)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((m : ℝ) * |c| * u ^ 2 / n) := by ring_nf

/-- **Polynomial-vs-`rpow` dominance, re-derived** (the copy in `DeBruijnGeneral.lean` is
`private`): for `b > 2`, `u^(b-2) → ∞`, so `c u² + L u ≤ u^b` eventually as `u → ∞`. -/
private theorem poly_le_rpow_atTop_gen (c L b : ℝ) (hb : 2 < b) :
    ∀ᶠ u : ℝ in Filter.atTop, c * u ^ 2 + L * u ≤ u ^ b := by
  have hbtendsto : Tendsto (fun u : ℝ => u ^ (b - 2)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hev := hbtendsto.eventually_ge_atTop (2 * (|c| + |L| + 1))
  filter_upwards [hev, Filter.eventually_ge_atTop (1:ℝ)] with u hu hu1
  have hu0 : (0:ℝ) < u := by linarith
  have hu2eq : u ^ (2:ℝ) = u ^ 2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hub : u ^ b = u ^ 2 * u ^ (b - 2) := by
    have e1 : u ^ b = u ^ ((2:ℝ) + (b - 2)) := by congr 1; ring
    rw [e1, Real.rpow_add hu0, hu2eq]
  have hu2nonneg : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have key : u ^ 2 * (2 * (|c| + |L| + 1)) ≤ u ^ b := by
    rw [hub]; exact mul_le_mul_of_nonneg_left hu hu2nonneg
  have hu_le_usq : u ≤ u ^ 2 := by nlinarith [hu1]
  have hLu : L * u ≤ |L| * u ^ 2 := by
    have h1 : L * u ≤ |L| * u := mul_le_mul_of_nonneg_right (le_abs_self L) hu0.le
    have h2 : |L| * u ≤ |L| * u ^ 2 := mul_le_mul_of_nonneg_left hu_le_usq (abs_nonneg L)
    linarith
  have hcu : c * u ^ 2 ≤ |c| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) hu2nonneg
  have hsum_le : (|c| + |L|) * u ^ 2 ≤ u ^ 2 * (2 * (|c| + |L| + 1)) := by
    have hle : (|c| + |L| : ℝ) ≤ 2 * (|c| + |L| + 1) := by nlinarith [abs_nonneg c, abs_nonneg L]
    calc (|c| + |L|) * u ^ 2 = u ^ 2 * (|c| + |L|) := by ring
      _ ≤ u ^ 2 * (2 * (|c| + |L| + 1)) := mul_le_mul_of_nonneg_left hle hu2nonneg
  have habs_expand : |c| * u ^ 2 + |L| * u ^ 2 = (|c| + |L|) * u ^ 2 := by ring
  linarith [key, hLu, hcu, hsum_le, habs_expand]

/-- **`u^k ≤ e^{ku}` for every `u ≥ 0`, natural `k`** (`u ≤ e^u` raised to the `k`-th power). -/
private theorem pow_le_exp_nat_mul_local {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k ≤ Real.exp ((k : ℝ) * u) := by
  have h1 : u ≤ Real.exp u := by nlinarith [Real.add_one_le_exp u]
  calc u ^ k ≤ (Real.exp u) ^ k := pow_le_pow_left₀ hu h1 k
    _ = Real.exp ((k : ℝ) * u) := by rw [← Real.exp_nat_mul]

/-- **The super-Gaussian majorant with a polynomial weight `u^k`, re-derived and generalized**
(a single lemma with an explicit power `k`, replacing the two separate `private` lemmas
`DeBruijnGeneral.superGaussian_majorant_integrable` (`k = 0`) and
`DeBruijnGeneral.superGaussian_majorant_deriv_integrable` (`k = 1`); here also used at `k = 2`
for the second derivative): `u^k · e^{c u²}|K(u)|e^{au}` is integrable on `Ioi 0`. Same route:
`|u|^b` (`b > 2`) eventually dominates `c u² + (a+k+1) u`, giving `O(e^{-u})` decay via
`u^k ≤ e^{ku}` (`pow_le_exp_nat_mul_local`). -/
private theorem superGaussian_majorant_pow_integrable {K : ℝ → ℝ} (hK : SuperGaussian K) (k : ℕ)
    (c a : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ k * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, b, hb, hC⟩ := hK.bound
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (-(|(0:ℝ)| ^ b)) := Real.exp_pos _
    nlinarith [h0, abs_nonneg (K 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous (fun u : ℝ => u ^ k * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u))) := by
    have := hK.cont
    fun_prop
  have hbig : (fun u : ℝ => u ^ k * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_rpow_atTop_gen c (a + (k:ℝ) + 1) b hb, Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |K u| ≤ C * Real.exp (-(|u| ^ b)) := hC u
    rw [abs_of_nonneg hu0] at h1
    have hcomb : Real.exp (-(u ^ b)) * Real.exp (a * u) ≤ Real.exp (-((k:ℝ) + 1) * u - c * u ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hu]
    have hstep0 : Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u) ≤ C * Real.exp (-((k:ℝ) + 1) * u) := by
      calc Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)
          ≤ Real.exp (c * u ^ 2) * (C * Real.exp (-(u ^ b))) * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (c * u ^ 2) * (C * (Real.exp (-(u ^ b)) * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (c * u ^ 2) * (C * Real.exp (-((k:ℝ) + 1) * u - c * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-((k:ℝ) + 1) * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show c * u ^ 2 + (-((k:ℝ) + 1) * u - c * u ^ 2) = -((k:ℝ) + 1) * u by ring]
    have hub : u ^ k * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u))
        ≤ u ^ k * (C * Real.exp (-((k:ℝ) + 1) * u)) := mul_le_mul_of_nonneg_left hstep0 (pow_nonneg hu0 k)
    have hu_pow_exp : u ^ k ≤ Real.exp ((k : ℝ) * u) := pow_le_exp_nat_mul_local hu0 k
    have hfin : u ^ k * (C * Real.exp (-((k:ℝ) + 1) * u)) ≤ C * Real.exp (-u) := by
      have hstep1 : u ^ k * Real.exp (-((k:ℝ) + 1) * u)
          ≤ Real.exp ((k:ℝ) * u) * Real.exp (-((k:ℝ) + 1) * u) :=
        mul_le_mul_of_nonneg_right hu_pow_exp (Real.exp_pos _).le
      have heq : Real.exp ((k:ℝ) * u) * Real.exp (-((k:ℝ) + 1) * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at hstep1
      calc u ^ k * (C * Real.exp (-((k:ℝ) + 1) * u)) = C * (u ^ k * Real.exp (-((k:ℝ) + 1) * u)) := by ring
        _ ≤ C * Real.exp (-u) := mul_le_mul_of_nonneg_left hstep1 hCnn
    have hbound : u ^ k * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u ^ k * (Real.exp (c * u ^ 2) * |K u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

theorem Kstep_integrable {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (n m : ℕ) (z : ℂ) :
    IntegrableOn (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  have hmaj0 := superGaussian_majorant_pow_integrable hK 0 (c₀ + (m : ℝ) * |c| / n) |z.im|
  simp only [pow_zero, one_mul] at hmaj0
  have hcont : Continuous (fun u : ℝ =>
      (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ) * Complex.cos (z * u)) := by
    have := hK.cont
    unfold heat
    fun_prop
  apply hmaj0.mono' hcont.aestronglyMeasurable.restrict
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)‖
      = |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * |K u| := by
    unfold heat
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    ring
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rwa [him, abs_mul, abs_of_pos hu0] at hb
  have h3 : |1 + c * u ^ 2 / n| ^ m ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) :=
    Kstep_weight_abs_le c n m u
  rw [h1]
  have hfin : |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * |K u| * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) * |K u| * Real.exp (|z.im| * u) := by
    have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2)
        = Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * |K u| * ‖Complex.cos (z * (u : ℂ))‖
        ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2) * |K u|
            * Real.exp (|z.im| * u) := by
          gcongr
      _ = Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) * |K u| * Real.exp (|z.im| * u) := by
          rw [hcomb]
  exact hfin

/-- **The `z`-derivative of `Kstep K c₀ c n m` as an integral**, mirroring
`NewmanMonotone.Hstep_hasDerivAt_local` (`private` there) with `heat c₀ K` in place of
`Real.exp (t₀ u²) Phi u`, and `superGaussian_majorant_pow_integrable hK 1` (`u^1`-weighted) in
place of `NewmanMonotone.integrable_majorant_deriv_local`. -/
private theorem Kstep_hasDerivAt_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (n m : ℕ)
    (z₀ : ℂ) :
    Integrable
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
    HasDerivAt (Kstep K c₀ c n m)
      (∫ u in Set.Ioi (0 : ℝ),
        (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) z₀ := by
  set T : ℝ := c₀ + (m : ℝ) * |c| / n with hTdef
  set A : ℝ := |z₀.im| + 1 with hAdef
  have hmaj1 := superGaussian_majorant_pow_integrable hK 1 T A
  simp only [pow_one] at hmaj1
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀,
      AEStronglyMeasurable
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with z
    have hcont : Continuous
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * Complex.cos (z * u)) := by
      have := hK.cont
      unfold heat
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z₀ * u))
      (Set.Ioi (0 : ℝ)) := Kstep_integrable hK c₀ c n m z₀
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * (-Complex.sin (z₀ * u)) * (u : ℂ)) := by
      have := hK.cont
      unfold heat
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        ‖(((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)‖
          ≤ u * (Real.exp (T * u ^ 2) * |K u| * Real.exp (A * u)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu z hz
    have hu0 : 0 < u := hu
    have hballdist : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have hzim : |z.im| ≤ A := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        have hle := Complex.abs_im_le_norm (z - z₀)
        simpa [Complex.sub_im] using hle
      have h2 : |z.im - z₀.im| < 1 := lt_of_le_of_lt h1 hballdist
      calc |z.im| = |z₀.im + (z.im - z₀.im)| := by ring_nf
        _ ≤ |z₀.im| + |z.im - z₀.im| := abs_add_le _ _
        _ ≤ |z₀.im| + 1 := by linarith
        _ = A := hAdef.symm
    have hsin : ‖Complex.sin (z * (u : ℂ))‖ ≤ Real.exp (A * u) := by
      have hb := norm_sin_le_local (z * (u : ℂ))
      have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0.le))
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖(((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)‖
        = |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * |K u| := by
      unfold heat
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring
    have h2 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    rw [h1, h2]
    have hweight : |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) ≤ Real.exp (T * u ^ 2) := by
      have hw := Kstep_weight_abs_le c n m u
      have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2)
          = Real.exp (T * u ^ 2) := by
        rw [hTdef, ← Real.exp_add]; ring_nf
      calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2)
          ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
        _ = Real.exp (T * u ^ 2) := hcomb
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * |K u| * ‖Complex.sin (z * (u : ℂ))‖ * u
        ≤ Real.exp (T * u ^ 2) * |K u| * Real.exp (A * u) * u := by
          gcongr
      _ = u * (Real.exp (T * u ^ 2) * |K u| * Real.exp (A * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt
          (fun w : ℂ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
            * Complex.cos (w * u))
          ((((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
            * (-Complex.sin (z * u)) * (u : ℂ)) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ (fun w : ℂ => w * (u : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      (Complex.hasDerivAt_cos (z * (u : ℂ))).comp z h1
    have h3 := h2.const_mul ((((1 + c * u ^ 2 / n) ^ m * heat c₀ K u)) : ℂ)
    convert h3 using 1
    · funext y
      simp only [Function.comp_apply]
      push_cast
      ring
    · push_cast
      ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hFmeas hFint hF'meas hbound hmaj1 hdiff

theorem Kstep_differentiable {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (n m : ℕ) :
    Differentiable ℂ (Kstep K c₀ c n m) := by
  exact fun z₀ => (Kstep_hasDerivAt_local hK c₀ c n m z₀).2.differentiableAt

/-- Differentiating twice under the integral brings down `−u²`. -/
theorem deriv_deriv_Kstep {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (n m : ℕ) (z : ℂ) :
    deriv (deriv (Kstep K c₀ c n m)) z =
      - ∫ u in Set.Ioi (0 : ℝ),
        ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ) * Complex.cos (z * u) := by
  set T : ℝ := c₀ + (m : ℝ) * |c| / n with hTdef
  have hderivHt : deriv (Kstep K c₀ c n m) = fun w : ℂ =>
      ∫ u in Set.Ioi (0 : ℝ),
        (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * (-Complex.sin (w * u)) * (u : ℂ) :=
    funext fun w => (Kstep_hasDerivAt_local hK c₀ c n m w).2.deriv
  rw [hderivHt]
  have hmaj2 := superGaussian_majorant_pow_integrable hK 2 T (|z.im| + 1)
  have hFmeas : ∀ᶠ w : ℂ in nhds z,
      AEStronglyMeasurable
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * (-Complex.sin (w * u)) * (u : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with w
    have hcont : Continuous
        (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * (-Complex.sin (w * u)) * (u : ℂ)) := by
      have := hK.cont
      unfold heat
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * (-Complex.sin (z * u)) * (u : ℂ))
      (Set.Ioi (0 : ℝ)) := (Kstep_hasDerivAt_local hK c₀ c n m z).1
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => -(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z * u)))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ => -(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
          * Complex.cos (z * u))) := by
      have := hK.cont
      unfold heat
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball z 1,
        ‖-(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
            * Complex.cos (w * u))‖
          ≤ u ^ 2 * (Real.exp (T * u ^ 2) * |K u| * Real.exp ((|z.im| + 1) * u)) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu w hw
    have hu0 : 0 < u := hu
    have hballdist : ‖w - z‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    have hwim : |w.im| ≤ |z.im| + 1 := by
      have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
        have hle := Complex.abs_im_le_norm (w - z)
        simpa [Complex.sub_im] using hle
      have h2 : |w.im - z.im| < 1 := lt_of_le_of_lt h1 hballdist
      calc |w.im| = |z.im + (w.im - z.im)| := by ring_nf
        _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
        _ ≤ |z.im| + 1 := by linarith
    have hcos_le : ‖Complex.cos (w * (u : ℂ))‖ ≤ Real.exp ((|z.im| + 1) * u) := by
      have hb := norm_cos_le_local (w * (u : ℂ))
      have him : (w * (u : ℂ)).im = w.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwim hu0.le))
    rw [norm_neg, norm_mul]
    have h1 : ‖((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)‖
        = |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * (u ^ 2 * |K u|) := by
      unfold heat
      rw [Complex.norm_real, Real.norm_eq_abs,
        show u ^ 2 * (1 + c * u ^ 2 / n) ^ m * (Real.exp (c₀ * u ^ 2) * K u)
            = (1 + c * u ^ 2 / n) ^ m * Real.exp (c₀ * u ^ 2) * (u ^ 2 * K u) by ring,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (sq_nonneg u),
        abs_pow]
    rw [h1]
    have hweight : |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) ≤ Real.exp (T * u ^ 2) := by
      have hw' := Kstep_weight_abs_le c n m u
      have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2)
          = Real.exp (T * u ^ 2) := by
        rw [hTdef, ← Real.exp_add]; ring_nf
      calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2)
          ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2) :=
            mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
        _ = Real.exp (T * u ^ 2) := hcomb
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * (u ^ 2 * |K u|)
        * ‖Complex.cos (w * (u : ℂ))‖
        ≤ Real.exp (T * u ^ 2) * (u ^ 2 * |K u|) * Real.exp ((|z.im| + 1) * u) := by
          gcongr
      _ = u ^ 2 * (Real.exp (T * u ^ 2) * |K u| * Real.exp ((|z.im| + 1) * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball z 1,
        HasDerivAt
          (fun w' : ℂ => (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
            * (-Complex.sin (w' * u)) * (u : ℂ))
          (-(((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
            * Complex.cos (w * u))) w := by
    filter_upwards with u w _
    have h1 : HasDerivAt (fun w' : ℂ => w' * (u : ℂ)) (u : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.sin ∘ (fun w' : ℂ => w' * (u : ℂ)))
        (Complex.cos (w * (u : ℂ)) * (u : ℂ)) w :=
      (Complex.hasDerivAt_sin (w * (u : ℂ))).comp w h1
    have h3 := h2.neg
    have h4 := h3.const_mul ((((1 + c * u ^ 2 / n) ^ m * heat c₀ K u)) : ℂ)
    have h5 := h4.mul_const (u : ℂ)
    convert h5 using 1
    · funext y
      simp only [Function.comp_apply, Pi.neg_apply]
      push_cast
      ring
    · push_cast
      ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z one_pos) hFmeas hFint hF'meas hbound hmaj2 hdiff
  rw [hderiv.deriv, MeasureTheory.integral_neg]

/-- **The second-derivative integrand is itself integrable** (needed to split `Kstep_succ`'s
integral): same domination as `Kstep_integrable`, with the extra `u²` weight absorbed by
`superGaussian_majorant_pow_integrable hK 2`. -/
private theorem Kstep_deriv2_integrand_integrable {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ)
    (n m : ℕ) (z : ℂ) :
    IntegrableOn (fun u : ℝ =>
      ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  have hmaj2 := superGaussian_majorant_pow_integrable hK 2 (c₀ + (m : ℝ) * |c| / n) |z.im|
  have hcont : Continuous (fun u : ℝ =>
      ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z * u)) := by
    have := hK.cont
    unfold heat
    fun_prop
  apply hmaj2.mono' hcont.aestronglyMeasurable.restrict
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)‖
      = |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * (u ^ 2 * |K u|) := by
    unfold heat
    rw [Complex.norm_real, Real.norm_eq_abs,
      show u ^ 2 * (1 + c * u ^ 2 / n) ^ m * (Real.exp (c₀ * u ^ 2) * K u)
          = (1 + c * u ^ 2 / n) ^ m * Real.exp (c₀ * u ^ 2) * (u ^ 2 * K u) by ring,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (sq_nonneg u), abs_pow]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rwa [him, abs_mul, abs_of_pos hu0] at hb
  have hweight : |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2)
      ≤ Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) := by
    have hw' := Kstep_weight_abs_le c n m u
    have hcomb : Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2)
        = Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2)
        ≤ Real.exp ((m : ℝ) * |c| * u ^ 2 / n) * Real.exp (c₀ * u ^ 2) :=
          mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
      _ = Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) := hcomb
  rw [h1]
  calc |1 + c * u ^ 2 / n| ^ m * Real.exp (c₀ * u ^ 2) * (u ^ 2 * |K u|)
      * ‖Complex.cos (z * (u : ℂ))‖
      ≤ Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) * (u ^ 2 * |K u|) * Real.exp (|z.im| * u) := by
        gcongr
    _ = u ^ 2 * (Real.exp ((c₀ + (m : ℝ) * |c| / n) * u ^ 2) * |K u| * Real.exp (|z.im| * u)) := by
        ring

/-- **One Trotter step**: `Kstep (m+1) = Kstep m − (c/n)·(Kstep m)''`. -/
theorem Kstep_succ {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (n m : ℕ) (hn : 0 < n) :
    Kstep K c₀ c n (m + 1) =
      fun z => Kstep K c₀ c n m z - ((c / n : ℝ) : ℂ) * deriv (deriv (Kstep K c₀ c n m)) z := by
  funext z
  have hInt1 : IntegrableOn (fun u : ℝ =>
      (((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := Kstep_integrable hK c₀ c n m z
  have hInt2 : IntegrableOn (fun u : ℝ =>
      ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := Kstep_deriv2_integrand_integrable hK c₀ c n m z
  have hcongr : Set.EqOn
      (fun u : ℝ => (((1 + c * u ^ 2 / n) ^ (m + 1) * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z * u))
      (fun u : ℝ =>
        ((((1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ) * Complex.cos (z * u))
          + ((c / n : ℝ) : ℂ)
            * (((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
              * Complex.cos (z * u)))
      (Set.Ioi (0 : ℝ)) := by
    intro u _
    have hpow : (1 + c * u ^ 2 / n) ^ (m + 1) * heat c₀ K u
        = (1 + c * u ^ 2 / n) ^ m * heat c₀ K u
          + (c / n) * (u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u) := by
      rw [pow_succ]; ring
    show (((1 + c * u ^ 2 / n) ^ (m + 1) * heat c₀ K u : ℝ) : ℂ)
        * Complex.cos (z * u) = _
    rw [hpow]
    push_cast
    ring
  have hKstep_eq : Kstep K c₀ c n (m + 1) z
      = Kstep K c₀ c n m z
        + ((c / n : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
            ((u ^ 2 * (1 + c * u ^ 2 / n) ^ m * heat c₀ K u : ℝ) : ℂ)
              * Complex.cos (z * u) := by
    unfold Kstep
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_add hInt1 (hInt2.const_mul _), MeasureTheory.integral_const_mul]
  rw [hKstep_eq, deriv_deriv_Kstep hK]
  ring

/-- Each step preserves the class (Hermite–Poulain, via `realRootedApprox_sub_deriv2`). -/
theorem realRootedApprox_Kstep {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n)
    (h : RealRootedApprox (transform (heat c₀ K))) : ∀ m, RealRootedApprox (Kstep K c₀ c n m) := by
  intro m
  induction m with
  | zero => rw [Kstep_zero]; exact h
  | succ m ih =>
    have hcn : 0 ≤ c / n := div_nonneg hc (Nat.cast_nonneg n)
    have hfdiff : Differentiable ℂ (Kstep K c₀ c n m) := Kstep_differentiable hK c₀ c n m
    have hstep := realRootedApprox_sub_deriv2 (c := c / n) hcn hfdiff ih
    rwa [← Kstep_succ hK c₀ c n m hn] at hstep

/-- **`(1 + t/n)^n ≤ e^t` for `t ≥ 0`, every `n`**, re-derived (the copy in `NewmanMonotone.lean`
is `private`). -/
private theorem one_add_div_pow_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (1 + t / n) ^ n ≤ Real.exp t := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp
    exact ht
  · have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    have h1 : (0 : ℝ) ≤ 1 + t / n := by
      have := div_nonneg ht (Nat.cast_nonneg n)
      linarith
    have h2 : 1 + t / n ≤ Real.exp (t / n) := by linarith [Real.add_one_le_exp (t / n)]
    calc (1 + t / n) ^ n ≤ (Real.exp (t / n)) ^ n := pow_le_pow_left₀ h1 h2 n
      _ = Real.exp t := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp

/-- **The Trotter term is trapped between `0` and the target Gaussian** (generic, no `K`
dependence, mirror of `NewmanMonotone.Hstep_diag_diff_integral_dominated`). -/
private theorem Kstep_diag_diff_dominated_local (c₀ c : ℝ) (hc : 0 ≤ c) (n : ℕ) (u : ℝ) :
    |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
      ≤ Real.exp ((c₀ + c) * u ^ 2) := by
  have hAle : (1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) ≤ Real.exp ((c₀ + c) * u ^ 2) := by
    have h1 : (1 + c * u ^ 2 / n) ^ n ≤ Real.exp (c * u ^ 2) :=
      one_add_div_pow_le_exp (by positivity) n
    have h2 : Real.exp (c * u ^ 2) * Real.exp (c₀ * u ^ 2) = Real.exp ((c₀ + c) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    calc (1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2)
        ≤ Real.exp (c * u ^ 2) * Real.exp (c₀ * u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((c₀ + c) * u ^ 2) := h2
  have hA0 : 0 ≤ (1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The diagonal difference integrand is integrable, dominated by `e^{(c₀+c)u²}|K(u)|e^{Ru}`
(`superGaussian_majorant_pow_integrable hK 0`). -/
private theorem Kstep_diag_diff_integrable_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ)
    (hc : 0 ≤ c) (n : ℕ) (R : ℝ) :
    IntegrableOn (fun u : ℝ =>
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
        * |K u| * Real.exp (R * u)) (Set.Ioi (0 : ℝ)) := by
  have hg0 := superGaussian_majorant_pow_integrable hK 0 (c₀ + c) R
  simp only [pow_zero, one_mul] at hg0
  have hmeas : AEStronglyMeasurable (fun u : ℝ =>
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
        * |K u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := hK.cont
    fun_prop
  apply hg0.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
  have hb := Kstep_diag_diff_dominated_local c₀ c hc n u
  have hnn : (0 : ℝ) ≤ |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
      * |K u| * Real.exp (R * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  gcongr

/-- **The diagonal difference integral tends to `0`.** Dominated convergence: pointwise
`(1+c u²/n)^n·e^{c₀u²} → e^{(c₀+c)u²}` (`Real.tendsto_one_add_div_pow_exp`), dominated by
`e^{(c₀+c)u²}|K(u)|e^{Ru}`. -/
private theorem tendsto_Kstep_diag_diff_integral_zero_local {K : ℝ → ℝ} (hK : SuperGaussian K)
    (c₀ c : ℝ) (hc : 0 ≤ c) (R : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ),
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
        * |K u| * Real.exp (R * u)) atTop (𝓝 0) := by
  have hbound_int : IntegrableOn (fun u : ℝ => Real.exp ((c₀ + c) * u ^ 2) * |K u| * Real.exp (R * u))
      (Set.Ioi (0 : ℝ)) := by
    have h0 := superGaussian_majorant_pow_integrable hK 0 (c₀ + c) R
    simpa using h0
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (fun u : ℝ =>
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
        * |K u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with n
    have := hK.cont
    fun_prop
  have hle : ∀ᶠ n : ℕ in atTop, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖|(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
          * |K u| * Real.exp (R * u)‖
        ≤ Real.exp ((c₀ + c) * u ^ 2) * |K u| * Real.exp (R * u) := by
    filter_upwards with n
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u _
    have hb := Kstep_diag_diff_dominated_local c₀ c hc n u
    have hnn : (0 : ℝ) ≤
        |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
          * |K u| * Real.exp (R * u) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    gcongr
  have hlim : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ => |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2)
          - Real.exp ((c₀ + c) * u ^ 2)| * |K u| * Real.exp (R * u)) atTop (𝓝 0) := by
    filter_upwards with u
    have h1 : Tendsto (fun n : ℕ => (1 + c * u ^ 2 / n) ^ n) atTop (𝓝 (Real.exp (c * u ^ 2))) :=
      Real.tendsto_one_add_div_pow_exp (c * u ^ 2)
    have h2 : Tendsto (fun n : ℕ => (1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2)) atTop
        (𝓝 (Real.exp (c * u ^ 2) * Real.exp (c₀ * u ^ 2))) := h1.mul_const _
    have h3 : Real.exp (c * u ^ 2) * Real.exp (c₀ * u ^ 2) = Real.exp ((c₀ + c) * u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3] at h2
    have h4 : Tendsto (fun n : ℕ =>
        (1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2))
        atTop (𝓝 0) := by
      have := h2.sub (tendsto_const_nhds (x := Real.exp ((c₀ + c) * u ^ 2)))
      simpa using this
    have h5 : Tendsto (fun n : ℕ =>
        |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|)
        atTop (𝓝 0) := by
      have := h4.abs
      simpa using this
    have := h5.mul_const (|K u| * Real.exp (R * u))
    simpa [mul_assoc] using this
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => Real.exp ((c₀ + c) * u ^ 2) * |K u| * Real.exp (R * u)) hmeas hle hbound_int hlim
  rwa [MeasureTheory.integral_zero] at hDCT

/-- **`Kstep_{n,n} - transform(heat (c₀+c) K)` as a single integral**. -/
private theorem Kstep_diag_sub_integral_local {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ)
    (n : ℕ) (z : ℂ) :
    Kstep K c₀ c n n z - transform (heat (c₀ + c) K) z = ∫ u in Set.Ioi (0 : ℝ),
      (((1 + c * u ^ 2 / n) ^ n * heat c₀ K u - heat (c₀ + c) K u : ℝ) : ℂ)
        * Complex.cos (z * u) := by
  unfold Kstep transform
  rw [← MeasureTheory.integral_sub (Kstep_integrable hK c₀ c n n z) (heat_integrable hK (c₀ + c) z)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  push_cast
  ring

/-- **The uniform distance bound**, `z`-independent, for `‖z‖ ≤ R`. -/
private theorem Kstep_diag_dist_le_local {K : ℝ → ℝ} (hK : SuperGaussian K) {c₀ c : ℝ} (hc : 0 ≤ c)
    {n : ℕ} {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Kstep K c₀ c n n z - transform (heat (c₀ + c) K) z‖ ≤ ∫ u in Set.Ioi (0 : ℝ),
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
        * |K u| * Real.exp (R * u) := by
  rw [Kstep_diag_sub_integral_local hK c₀ c n z]
  apply MeasureTheory.norm_integral_le_of_norm_le (Kstep_diag_diff_integrable_local hK c₀ c hc n R)
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((1 + c * u ^ 2 / n) ^ n * heat c₀ K u - heat (c₀ + c) K u : ℝ) : ℂ)‖
      = |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)| * |K u| := by
    unfold heat
    rw [Complex.norm_real, Real.norm_eq_abs,
      show (1 + c * u ^ 2 / n) ^ n * (Real.exp (c₀ * u ^ 2) * K u) - Real.exp ((c₀ + c) * u ^ 2) * K u
          = ((1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)) * K u by ring,
      abs_mul]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (R * u) := by
    have hb := norm_cos_le_local (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hu0] at hb
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have hzim : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
    exact mul_le_mul_of_nonneg_right hzim hu0.le
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Uniform convergence on a closed ball.** -/
private theorem tendsto_Kstep_uniformlyOn_closedBall_local {K : ℝ → ℝ} (hK : SuperGaussian K)
    (c₀ c : ℝ) (hc : 0 ≤ c) (R : ℝ) :
    TendstoUniformlyOn (fun n z => Kstep K c₀ c n n z) (transform (heat (c₀ + c) K)) atTop
      (Metric.closedBall (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hD := tendsto_Kstep_diag_diff_integral_zero_local hK c₀ c hc R
  have hev : ∀ᶠ n : ℕ in atTop, (∫ u in Set.Ioi (0 : ℝ),
      |(1 + c * u ^ 2 / n) ^ n * Real.exp (c₀ * u ^ 2) - Real.exp ((c₀ + c) * u ^ 2)|
        * |K u| * Real.exp (R * u)) < ε :=
    hD.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with n hn z hz
  have hzR : ‖z‖ ≤ R := by
    have hmem := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm, sub_zero] at hmem
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt (Kstep_diag_dist_le_local hK hc hzR) hn

/-- The diagonal `m = n` converges locally uniformly to the heated transform (`(1 + x/n)^n → e^x`,
`(1 + x/n)^n ≤ e^x`, dominated convergence against the super-Gaussian majorant). -/
theorem tendsto_Kstep_diag {K : ℝ → ℝ} (hK : SuperGaussian K) (c₀ c : ℝ) (hc : 0 ≤ c) :
    TendstoLocallyUniformly (fun (n : ℕ) (z : ℂ) => Kstep K c₀ c n n z) (transform (heat (c₀ + c) K)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro S hS
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
  exact (tendsto_Kstep_uniformlyOn_closedBall_local hK c₀ c hc (max r 0)).mono
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))

/-- **Newman's monotonicity on the approximation class, for every super-Gaussian kernel.** -/
theorem newmanMonotone_approx_general {K : ℝ → ℝ} (hK : SuperGaussian K) {c₀ c : ℝ} (hc : c₀ ≤ c)
    (h : RealRootedApprox (transform (heat c₀ K))) : RealRootedApprox (transform (heat c K)) := by
  have hcnn : 0 ≤ c - c₀ := by linarith
  have heq : transform (heat c K) = transform (heat (c₀ + (c - c₀)) K) := by norm_num
  rw [heq]
  refine realRootedApprox_of_tendstoLocallyUniformly ?_ (tendsto_Kstep_diag hK c₀ (c - c₀) hcnn)
  intro n
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [Kstep_zero]
    exact h
  · exact realRootedApprox_Kstep hK c₀ (c - c₀) hcnn n hnpos h n

/-! ## 2. The general de Bruijn–Newman constant on the class -/

/-- The real-rooted-approximable heat times of `K`. -/
def ApproxTimesK (K : ℝ → ℝ) : Set ℝ := {c : ℝ | RealRootedApprox (transform (heat c K))}

/-- `Λ_DN(K) := inf {c | transform (heat c K) ∈ RealRootedApprox}` (Newman–Wu's `Λ_DN(ρ)` for a density, on the class). -/
def LambdaDN (K : ℝ → ℝ) : ℝ := sInf (ApproxTimesK K)

theorem approxTimesK_upward {K : ℝ → ℝ} (hK : SuperGaussian K) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂)
    (h₁ : c₁ ∈ ApproxTimesK K) : c₂ ∈ ApproxTimesK K :=
  newmanMonotone_approx_general hK h h₁

/-- de Bruijn's Theorem 13: a strip bound at time `c` puts `c + Δ²/2` in the class. -/
theorem mem_approxTimesK_of_strip {K : ℝ → ℝ} (hK : SuperGaussian K) {Δ : ℝ} (c : ℝ) (hΔ : 0 < Δ)
    (h : StripApprox Δ (transform (heat c K))) : c + Δ ^ 2 / 2 ∈ ApproxTimesK K :=
  realRootedApprox_of_deBruijn_thm13 hK c hΔ h

theorem lambdaDN_le_of_strip {K : ℝ → ℝ} (hK : SuperGaussian K) (hbdd : BddBelow (ApproxTimesK K)) {Δ : ℝ}
    (c : ℝ) (hΔ : 0 < Δ) (h : StripApprox Δ (transform (heat c K))) : LambdaDN K ≤ c + Δ ^ 2 / 2 :=
  csInf_le hbdd (mem_approxTimesK_of_strip hK c hΔ h)

/-- At `K = Φ` the general class is `LambdaClass.ApproxTimes` (`H_eq_transform_heat_Phi`). -/
theorem approxTimesK_Phi : ApproxTimesK Phi = ApproxTimes := by
  unfold ApproxTimesK ApproxTimes
  ext c
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, H_eq_transform_heat_Phi]

theorem lambdaDN_Phi : LambdaDN Phi = Lambda' := by
  unfold LambdaDN Lambda'
  rw [approxTimesK_Phi]

theorem lambdaDN_Phi_le_eighth : LambdaDN Phi ≤ 1 / 8 :=
  lambdaDN_Phi ▸ lambda'_le_eighth

/-- **`RH ↔ Λ_DN(Φ) ≤ 0`** on the class, no citation (through `LambdaClass.rh_iff_lambda'_nonpos`). -/
theorem rh_iff_lambdaDN_Phi_nonpos : RiemannHypothesis.RiemannHypothesis ↔ LambdaDN Phi ≤ 0 :=
  lambdaDN_Phi ▸ rh_iff_lambda'_nonpos

end

end RHClose.NewmanGeneral
