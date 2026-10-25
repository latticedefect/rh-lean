/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.PolyaKernelSchwartz
import RHClose.LaguerrePolya
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# RHClose.DeBruijnNewman — the heat flow `H_t`, its structure, and `Λ`

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search (shown, re-run 2026-09-04).** `grep -rli "deBruijn|de_bruijn|Newman|RodgersTao|
HermiteBiehler|LaguerrePolya|heat.*real.*root"` over Mathlib and the three sibling trees: the only
hits are the citation of Newman 1974 in three Lee–Yang docstrings and our own
`RHClose/LaguerrePolya.lean` from tonight. The de Bruijn–Newman flow, the constant `Λ`, de Bruijn's
theorem and Rodgers–Tao are ABSENT as declarations from all four corpora. This file builds the
object and its elementary structure; the two hard theorems are named and left open.

**This file stands on:** `RiemannHypothesis/PolyaKernel.lean` (`Phi`, `PolyaTransform`),
`RiemannHypothesis/PolyaKernelSchwartz.lean` (`polya_even`, `polya_smooth`,
`polya_decay_two_sided` — `|Φ(u)| ≤ C e^{9|u|/2} e^{-π e^{2|u|}}`, DOUBLY exponential decay, which
is what makes `e^{t u²} Φ(u)` integrable for EVERY real `t`; `polyaMellinIntegrable_holds`),
`RHClose/LaguerrePolya.lean` (`RealRootedApprox`, `rh_of_realRootedApprox`),
`RiemannHypothesis/LeeYangBridge.lean` (`Xi_line`).

## The object (de Bruijn 1950; Newman 1976)

`H t z = ∫_{u > 0} e^{t u²} Φ(u) cos (z u) du`. At `t = 0` this is Pólya's integral, so `H 0` is
`Ξ` up to the tree's normalisation (`PolyaTransform`: `mellinWindow Φ ρ = ½ ξ ρ`). The doubly
exponential decay of `Φ` beats the Gaussian factor at every `t`, positive or negative, so `H t` is
entire in `z` for all `t`.

The classical picture, which this file makes expressible in the kernel for the first time:

* de Bruijn 1950: `H t` has only real zeros for `t ≥ 1/2`.
* Newman 1976: there is `Λ` with `H t` real-rooted exactly for `t ≥ Λ`.
* `Λ ≤ 0 ⟺ RH`; Rodgers–Tao proved the complementary bound `Λ ≥ 0`.
  **If RH holds, then `Λ = 0`.** The lower bound alone does not establish RH or place `Ξ`
  on the boundary of the real-rooted class. The remaining upper bound is substantive.

## What is proved here vs named

Proved (target): well-definedness, entirety, evenness, reality on `ℝ`, the backward heat equation
`∂_t H = −∂_z² H`, and `rh_of_H_zero_real_rooted` — the door, via `Xi_line` and Hurwitz.
Named and OPEN: `deBruijn_large_time` (real-rootedness for `t ≥ 1/2`) and
`newman_monotone` (real-rootedness is upward-closed in `t`). Those two are the classical hard
theorems; nothing here attempts them.
-/

namespace RHClose.DeBruijnNewman

open Complex Filter Topology MeasureTheory RiemannHypothesis.PolyaKernel

noncomputable section

/-- **The de Bruijn–Newman flow.** `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du`. -/
def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (Real.exp (t * u ^ 2) * Phi u : ℝ) * Complex.cos (z * u)

/-- **Polynomial-vs-double-exponential dominance.** `t u² + L u ≤ π e^{2u}` eventually as
`u → ∞`, for any fixed `t, L`: `u² = o(e^{2u})` (`isLittleO_pow_exp_pos_mul_atTop`), so `u²` is
eventually below `(π / (2(|t|+2))) · e^{2u}`; scaling by `2(|t|+2)` and combining with the
elementary bound `L u ≤ u²` (for `u ≥ |L|`) absorbs both the quadratic and linear terms. Used
with `L = 11/2` (`integrable_majorant`) and `L = 11/2 + |z.im|` (`integrable_majorant_shift`,
carrying the extra `e^{|z.im| u}` growth of `‖cos(zu)‖`). -/
private theorem poly_le_exp_two_mul (t L : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, t * u ^ 2 + L * u ≤ Real.pi * Real.exp (2 * u) := by
  have h2 : (fun x : ℝ => x ^ 2) =o[Filter.atTop] fun x => Real.exp (2 * x) :=
    isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ) < 2)
  have hεpos : (0:ℝ) < Real.pi / (2 * (|t| + 2)) := by positivity
  have hev := Asymptotics.isLittleO_iff.mp h2 hεpos
  filter_upwards [hev, Filter.eventually_ge_atTop (max 3 |L|)] with u hu huL
  have hu3 : (3:ℝ) ≤ u := le_trans (le_max_left _ _) huL
  have huL' : |L| ≤ u := le_trans (le_max_right _ _) huL
  have hu2' : u ^ 2 ≤ (Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u) := by
    have habs : ‖(u:ℝ) ^ 2‖ ≤ (Real.pi / (2 * (|t| + 2))) * ‖Real.exp (2 * u)‖ := hu
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (Real.exp_pos (2 * u))] at habs
  have hpos : (0:ℝ) < 2 * (|t| + 2) := by positivity
  have key : (2 * (|t| + 2)) * u ^ 2 ≤ Real.pi * Real.exp (2 * u) := by
    have hmul := mul_le_mul_of_nonneg_left hu2' hpos.le
    have hRHS : (2 * (|t| + 2)) * ((Real.pi / (2 * (|t| + 2))) * Real.exp (2 * u))
        = Real.pi * Real.exp (2 * u) := by
      field_simp
    rwa [hRHS] at hmul
  have hLu : L * u ≤ u ^ 2 := by nlinarith [le_abs_self L, huL', sq_nonneg u]
  have htu : t * u ^ 2 ≤ |t| * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg u)
  nlinarith [key, hLu, htu, sq_nonneg u, abs_nonneg t]

/-- The integrand's majorant: `e^{t u²} |Φ(u)| ≤ C e^{t u²} e^{9u/2} e^{-π e^{2u}}` on `u > 0`,
which is integrable for EVERY `t` because `Φ` decays doubly exponentially
(`polya_decay_two_sided`). -/
theorem integrable_majorant (t : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u|) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u|) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u|) =O[Filter.atTop]
      fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul t (11 / 2), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
        ≤ Real.exp (-u - t * u ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep : Real.exp (t * u ^ 2) * |Phi u| ≤ C * Real.exp (-u) := by
      calc Real.exp (t * u ^ 2) * |Phi u|
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)))) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-u) := by
            rw [mul_left_comm, ← Real.exp_add, show t * u ^ 2 + (-u - t * u ^ 2) = -u by ring]
    have hbound : Real.exp (t * u ^ 2) * |Phi u| ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]; exact hstep
    have hnn : (0:ℝ) ≤ Real.exp (t * u ^ 2) * |Phi u| := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- **`cos` is at most exponential in the imaginary part.** `‖cos w‖ ≤ e^{|Im w|}`, via
`cos w = cosh(wI)` (`Complex.cosh_mul_I`), `2 cosh x = e^x + e^{-x}` (`Complex.two_cosh`), and
`(wI).re = -Im w` (`Complex.mul_I_re`). -/
private theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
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

/-- **`sin` is at most exponential in the imaginary part.** `‖sin w‖ ≤ e^{|Im w|}`, via
`sin w * I = sinh(wI)` (`Complex.sinh_mul_I`) and the same `two_sinh`/`mul_I_re` route as
`norm_cos_le`. -/
private theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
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

/-- **The shifted majorant.** `e^{t u²} |Φ(u)| e^{a u}` is still integrable on `Ioi 0` for any
`a ≥ 0`: the extra linear growth `e^{a u}` is absorbed into the linear coefficient of
`poly_le_exp_two_mul` (`L = 11/2 + a`), which the double-exponential decay of `Φ` still beats. -/
private theorem integrable_majorant_shift (t a : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) =O[Filter.atTop]
      fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul t (11 / 2 + a), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (a * u)
        ≤ Real.exp (-u - t * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-u) := by
      calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
                  * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-u) := by
            rw [mul_left_comm, ← Real.exp_add, show t * u ^ 2 + (-u - t * u ^ 2) = -u by ring]
    have hbound : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]; exact hstep
    have hnn : (0:ℝ) ≤ Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- **The `u`-weighted majorant**, for the derivative of `H` under the integral: `u · e^{t u²}
|Φ(u)| e^{a u}` is integrable on `Ioi 0`. Same route as `integrable_majorant_shift`, but with one
extra unit of decay margin (`L = 13/2 + a`, giving `e^{-2u}` instead of `e^{-u}`) so that the
extra linear factor `u ≤ e^{u}` can be absorbed: `u · C e^{-2u} ≤ C e^{-u}`. -/
private theorem integrable_majorant_deriv (t a : ℝ) :
    IntegrableOn (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous
      (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul t (13 / 2 + a), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (a * u)
        ≤ Real.exp (-2 * u - t * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep0 : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-2 * u) := by
      calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
                  * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-2 * u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-2 * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show t * u ^ 2 + (-2 * u - t * u ^ 2) = -2 * u by ring]
    have hub : u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
        ≤ u * (C * Real.exp (-2 * u)) := mul_le_mul_of_nonneg_left hstep0 hu0
    have hu_exp : u ≤ Real.exp u := by nlinarith [Real.add_one_le_exp u]
    have hfin : u * (C * Real.exp (-2 * u)) ≤ C * Real.exp (-u) := by
      have hstep1 : u * Real.exp (-2 * u) ≤ Real.exp u * Real.exp (-2 * u) :=
        mul_le_mul_of_nonneg_right hu_exp (Real.exp_pos _).le
      have heq : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at hstep1
      calc u * (C * Real.exp (-2 * u)) = C * (u * Real.exp (-2 * u)) := by ring
        _ ≤ C * Real.exp (-u) := mul_le_mul_of_nonneg_left hstep1 hCnn
    have hbound : u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- **The `u²`-weighted majorant**, for the second derivative of `H` (in `z`) and the derivative
in `t`: `u² · e^{t u²} |Φ(u)| e^{a u}` is integrable on `Ioi 0`. Same route as
`integrable_majorant_deriv`, with two extra units of decay margin (`L = 15/2 + a`, giving
`e^{-3u}`) absorbing `u² ≤ e^{2u}`: `u² · C e^{-3u} ≤ C e^{-u}`. -/
private theorem integrable_majorant_deriv2 (t a : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0:ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0:ℝ) < Real.exp (9 * |(0:ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0:ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  have hcont : Continuous
      (fun u : ℝ => u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))) := by
    have := polya_smooth.continuous
    fun_prop
  have hbig : (fun u : ℝ => u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)))
      =O[Filter.atTop] fun u => Real.exp (-1 * u) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [poly_le_exp_two_mul t (15 / 2 + a), Filter.eventually_ge_atTop (0:ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have hcomb : Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)) * Real.exp (a * u)
        ≤ Real.exp (-3 * u - t * u ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hu]
    have hstep0 : Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) ≤ C * Real.exp (-3 * u) := by
      calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
          ≤ Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * Real.exp (a * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (t * u ^ 2)
              * (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))
                  * Real.exp (a * u))) := by ring
        _ ≤ Real.exp (t * u ^ 2) * (C * Real.exp (-3 * u - t * u ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCnn) (Real.exp_pos _).le
        _ = C * Real.exp (-3 * u) := by
            rw [mul_left_comm, ← Real.exp_add,
              show t * u ^ 2 + (-3 * u - t * u ^ 2) = -3 * u by ring]
    have hub : u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
        ≤ u ^ 2 * (C * Real.exp (-3 * u)) := mul_le_mul_of_nonneg_left hstep0 (sq_nonneg u)
    have hu_sq_exp : u ^ 2 ≤ Real.exp (2 * u) := by
      have h1 : (1 + u) ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : (1 + u) ^ 2 ≤ (Real.exp u) ^ 2 := by nlinarith [h1, hu0]
      have h3 : (Real.exp u) ^ 2 = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [h2, h3]
    have hfin : u ^ 2 * (C * Real.exp (-3 * u)) ≤ C * Real.exp (-u) := by
      have hstep1 : u ^ 2 * Real.exp (-3 * u) ≤ Real.exp (2 * u) * Real.exp (-3 * u) :=
        mul_le_mul_of_nonneg_right hu_sq_exp (Real.exp_pos _).le
      have heq : Real.exp (2 * u) * Real.exp (-3 * u) = Real.exp (-u) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq] at hstep1
      calc u ^ 2 * (C * Real.exp (-3 * u)) = C * (u ^ 2 * Real.exp (-3 * u)) := by ring
        _ ≤ C * Real.exp (-u) := mul_le_mul_of_nonneg_left hstep1 hCnn
    have hbound : u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
        ≤ C * Real.exp (-1 * u) := by
      rw [neg_one_mul]
      exact hub.trans hfin
    have hnn : (0:ℝ) ≤ u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (Real.exp_pos (-1 * u))]
    exact hbound
  exact integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn hbig

/-- `H t` is well defined: the integrand is integrable on `Ioi 0` for every `z`. -/
theorem integrable_integrand (t : ℝ) (z : ℂ) :
    IntegrableOn (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
      (Set.Ioi (0 : ℝ)) := by
  have hmaj := integrable_majorant_shift t |z.im|
  have hcont : Continuous
      (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) := by
    have := polya_smooth.continuous
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    hcont.aestronglyMeasurable.restrict
  apply hmaj.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)‖ = Real.exp (t * u ^ 2) * |Phi u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have him : (z * (u:ℂ)).im = z.im * u := by simp [Complex.mul_im]
  have h2 : ‖Complex.cos (z * (u:ℂ))‖ ≤ Real.exp (|z.im| * u) := by
    have hb := norm_cos_le (z * (u:ℂ))
    rw [him, abs_mul, abs_of_pos hu0] at hb
    exact hb
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The `z`-derivative of `H t` as an integral**, differentiating `cos(zu)` under the integral
sign (bringing down `-u sin(zu)`). Also records the integrability of the derivative integrand, so
this can be differentiated a second time (`H_heat_equation`). -/
private theorem H_hasDerivAt (t : ℝ) (z₀ : ℂ) :
    Integrable
      (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) ∧
    HasDerivAt (H t)
      (∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ)) z₀ := by
  set A : ℝ := |z₀.im| + 1 with hAdef
  have hmaj := integrable_majorant_deriv t A
  have hFmeas : ∀ᶠ z : ℂ in nhds z₀,
      AEStronglyMeasurable
        (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with z
    have hcont : Continuous
        (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hFint : IntegrableOn
      (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z₀ * u))
      (Set.Ioi (0 : ℝ)) := integrable_integrand t z₀
  have hF'meas : AEStronglyMeasurable
      (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous
        (fun u : ℝ =>
          ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z₀ * u)) * (u : ℂ)) := by
      have := polya_smooth.continuous
      fun_prop
    exact hcont.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        ‖((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z * u)) * (u : ℂ)‖
          ≤ u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (A * u)) := by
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
      have hb := norm_sin_le (z * (u : ℂ))
      have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos hu0] at hb
      exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzim hu0.le))
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)‖ = Real.exp (t * u ^ 2) * |Phi u| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    rw [h1, h2]
    calc Real.exp (t * u ^ 2) * |Phi u| * ‖Complex.sin (z * (u : ℂ))‖ * u
        ≤ Real.exp (t * u ^ 2) * |Phi u| * Real.exp (A * u) * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          exact mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = u * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp (A * u)) := by ring
  have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w : ℂ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (w * u))
          (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z * u)) * (u : ℂ)) z := by
    filter_upwards with u z _
    have h1 : HasDerivAt (fun w : ℂ => w * (u : ℂ)) (u : ℂ) z := by
      simpa using (hasDerivAt_id z).mul_const (u : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ (fun w : ℂ => w * (u : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * (u : ℂ)) z :=
      (Complex.hasDerivAt_cos (z * (u : ℂ))).comp z h1
    have h3 := h2.const_mul (((Real.exp (t * u ^ 2) * Phi u : ℝ)) : ℂ)
    convert h3 using 1
    ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) hFmeas hFint hF'meas hbound hmaj hdiff

/-- **`H t` is entire.** Differentiation under the integral sign, dominated by
`integrable_majorant` on each disc. -/
theorem H_differentiable (t : ℝ) : Differentiable ℂ (H t) := fun z₀ =>
  (H_hasDerivAt t z₀).2.differentiableAt

/-- **`H t` is even**: `cos` is even in `z u`. -/
theorem H_even (t : ℝ) (z : ℂ) : H t (-z) = H t z := by
  unfold H
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [neg_mul, Complex.cos_neg]

/-- **`H t` is real on the real axis** — the integrand is then real. -/
theorem H_real_on_real (t : ℝ) (x : ℝ) : (H t (x : ℂ)).im = 0 := by
  have hint := integrable_integrand t (x : ℂ)
  have himeq : (H t (x : ℂ)).im
      = ∫ u in Set.Ioi (0 : ℝ),
          (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((x : ℂ) * u)).im := by
    show RCLike.im (H t (x : ℂ)) = _
    rw [H, ← integral_im hint]
    rfl
  rw [himeq]
  have hzero : Set.EqOn
      (fun u : ℝ => (((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((x : ℂ) * u)).im)
      (fun _ : ℝ => (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    intro u _
    dsimp only
    have hcos : Complex.cos ((x : ℂ) * (u : ℂ)) = ((Real.cos (x * u) : ℝ) : ℂ) := by
      rw [show (x : ℂ) * (u : ℂ) = ((x * u : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_cos]
    rw [hcos, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]

/-- **The backward heat equation** `∂_t H = −∂_z² H`: differentiating under the integral,
`∂_t` brings down `u²` and `∂_z²` brings down `−u²`. -/
theorem H_heat_equation (t : ℝ) (z : ℂ) :
    deriv (fun s : ℝ => H s z) t = -(deriv (deriv (H t)) z) := by
  have hpart1 : deriv (fun s : ℝ => H s z) t
      = ∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u) := by
    have hmaj := integrable_majorant_deriv2 (t + 1) |z.im|
    have hFmeas : ∀ᶠ s : ℝ in nhds t,
        AEStronglyMeasurable
          (fun u : ℝ => ((Real.exp (s * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
          (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      filter_upwards with s
      have hcont : Continuous
          (fun u : ℝ => ((Real.exp (s * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) := by
        have := polya_smooth.continuous
        fun_prop
      exact hcont.aestronglyMeasurable.restrict
    have hFint : IntegrableOn
        (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
        (Set.Ioi (0 : ℝ)) := integrable_integrand t z
    have hF'meas : AEStronglyMeasurable
        (fun u : ℝ => ((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hcont : Continuous
          (fun u : ℝ =>
            ((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) := by
        have := polya_smooth.continuous
        fun_prop
      exact hcont.aestronglyMeasurable.restrict
    have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ s ∈ Metric.ball t 1,
          ‖((u ^ 2 * Real.exp (s * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)‖
            ≤ u ^ 2 * (Real.exp ((t + 1) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u)) := by
      filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu s hs
      have hu0 : 0 < u := hu
      have hs1 : s < t + 1 := by
        have hd := Metric.mem_ball.mp hs
        rw [Real.dist_eq] at hd
        have := (abs_lt.mp hd).2
        linarith
      have hexp_le : Real.exp (s * u ^ 2) ≤ Real.exp ((t + 1) * u ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs1.le (sq_nonneg u))
      have hcos_le : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (|z.im| * u) := by
        have hb := norm_cos_le (z * (u : ℂ))
        have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
        rwa [him, abs_mul, abs_of_pos hu0] at hb
      rw [norm_mul]
      have h1 : ‖((u ^ 2 * Real.exp (s * u ^ 2) * Phi u : ℝ) : ℂ)‖
          = u ^ 2 * Real.exp (s * u ^ 2) * |Phi u| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg u)]
      rw [h1]
      calc u ^ 2 * Real.exp (s * u ^ 2) * |Phi u| * ‖Complex.cos (z * (u : ℂ))‖
          ≤ u ^ 2 * Real.exp ((t + 1) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u) := by
            apply mul_le_mul _ hcos_le (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg u)) (abs_nonneg _)
        _ = u ^ 2 * (Real.exp ((t + 1) * u ^ 2) * |Phi u| * Real.exp (|z.im| * u)) := by ring
    have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ s ∈ Metric.ball t 1,
          HasDerivAt (fun s' : ℝ => ((Real.exp (s' * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))
            (((u ^ 2 * Real.exp (s * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)) s := by
      filter_upwards with u s _
      have h1 : HasDerivAt (fun s' : ℝ => s' * u ^ 2) (u ^ 2) s := by
        simpa using (hasDerivAt_id s).mul_const (u ^ 2)
      have h2 : HasDerivAt (fun s' : ℝ => Real.exp (s' * u ^ 2)) (Real.exp (s * u ^ 2) * u ^ 2) s :=
        h1.exp
      have h3 := h2.mul_const (Phi u)
      have h4 := h3.ofReal_comp.mul_const (Complex.cos (z * u))
      convert h4 using 1
      push_cast
      ring
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t one_pos) hFmeas hFint hF'meas hbound hmaj hdiff
    exact hderiv.deriv
  have hpart2 : deriv (deriv (H t)) z
      = -(∫ u in Set.Ioi (0 : ℝ), ((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)
          * Complex.cos (z * u)) := by
    have hderivHt : deriv (H t) = fun w : ℂ =>
        ∫ u in Set.Ioi (0 : ℝ),
          ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (w * u)) * (u : ℂ) :=
      funext fun w => (H_hasDerivAt t w).2.deriv
    rw [hderivHt]
    have hmaj := integrable_majorant_deriv2 t (|z.im| + 1)
    have hFmeas : ∀ᶠ w : ℂ in nhds z,
        AEStronglyMeasurable
          (fun u : ℝ =>
            ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (w * u)) * (u : ℂ))
          (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      filter_upwards with w
      have hcont : Continuous
          (fun u : ℝ =>
            ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (w * u)) * (u : ℂ)) := by
        have := polya_smooth.continuous
        fun_prop
      exact hcont.aestronglyMeasurable.restrict
    have hFint : IntegrableOn
        (fun u : ℝ =>
          ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (z * u)) * (u : ℂ))
        (Set.Ioi (0 : ℝ)) := (H_hasDerivAt t z).1
    have hF'meas : AEStronglyMeasurable
        (fun u : ℝ => -(((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)))
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hcont : Continuous
          (fun u : ℝ =>
            -(((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u))) := by
        have := polya_smooth.continuous
        fun_prop
      exact hcont.aestronglyMeasurable.restrict
    have hbound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ w ∈ Metric.ball z 1,
          ‖-(((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (w * u))‖
            ≤ u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp ((|z.im| + 1) * u)) := by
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
        have hb := norm_cos_le (w * (u : ℂ))
        have him : (w * (u : ℂ)).im = w.im * u := by simp [Complex.mul_im]
        rw [him, abs_mul, abs_of_pos hu0] at hb
        exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwim hu0.le))
      rw [norm_neg, norm_mul]
      have h1 : ‖((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ)‖
          = u ^ 2 * Real.exp (t * u ^ 2) * |Phi u| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg u)]
      rw [h1]
      calc u ^ 2 * Real.exp (t * u ^ 2) * |Phi u| * ‖Complex.cos (w * (u : ℂ))‖
          ≤ u ^ 2 * Real.exp (t * u ^ 2) * |Phi u| * Real.exp ((|z.im| + 1) * u) :=
            mul_le_mul_of_nonneg_left hcos_le (by positivity)
        _ = u ^ 2 * (Real.exp (t * u ^ 2) * |Phi u| * Real.exp ((|z.im| + 1) * u)) := by ring
    have hdiff : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ w ∈ Metric.ball z 1,
          HasDerivAt
            (fun w' : ℂ =>
              ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * (-Complex.sin (w' * u)) * (u : ℂ))
            (-(((u ^ 2 * Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (w * u))) w := by
      filter_upwards with u w _
      have h1 : HasDerivAt (fun w' : ℂ => w' * (u : ℂ)) (u : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (u : ℂ)
      have h2 : HasDerivAt (Complex.sin ∘ (fun w' : ℂ => w' * (u : ℂ)))
          (Complex.cos (w * (u : ℂ)) * (u : ℂ)) w :=
        (Complex.hasDerivAt_sin (w * (u : ℂ))).comp w h1
      have h3 := h2.neg
      have h4 := h3.const_mul (((Real.exp (t * u ^ 2) * Phi u : ℝ)) : ℂ)
      have h5 := h4.mul_const (u : ℂ)
      convert h5 using 1
      push_cast
      ring
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z one_pos) hFmeas hFint hF'meas hbound hmaj hdiff
    rw [hderiv.deriv, MeasureTheory.integral_neg]
  rw [hpart1, hpart2]
  ring

/-! ## `H 0` is `Ξ`, and the door -/

/-- **`H 0` as a Mellin window at `ρ = 1/2 + zI`**: the full-line window transform of `Φ` at
that point is `2 * H 0 z`, for EVERY complex `z` (`mellinWindow`'s own argument, `ρ - 1/2`, is
`zI` here, matching `H`'s frequency `z` directly — no `/2` rescaling anywhere in this chain).
Route: split `ℝ = Iic 0 ∪ Ioi 0` (`Set.Iic_union_Ioi`, `MeasureTheory.setIntegral_union`),
reflect the `Iic 0` half back onto `Ioi 0` (`integral_comp_neg_Ioi`) using `Φ`'s evenness
(`polya_even`), then combine the two resulting half-line exponentials into `2 cos(zw)`
(`Complex.two_cos`) — exactly `H`'s own integrand at `t = 0`. Both half-line Mellin
integrability facts come from `PolyaMellinIntegrable` at `ρ = 1/2 ± zI`
(`polyaMellinIntegrable_holds`, true for every complex `ρ`, not just `Re ρ > 1`). -/
private theorem mellinWindow_Phi_eq_two_H (z : ℂ) :
    RiemannHypothesis.ExplicitFormulaWindows.mellinWindow Phi (1 / 2 + z * I) = 2 * H 0 z := by
  set F : ℝ → ℂ := fun w => (Phi w : ℂ) * Complex.exp ((z * I) * (w : ℂ)) with hFdef
  have hMW : RiemannHypothesis.ExplicitFormulaWindows.mellinWindow Phi (1 / 2 + z * I)
      = ∫ w : ℝ, F w := by
    unfold RiemannHypothesis.ExplicitFormulaWindows.mellinWindow
    rw [hFdef]
    congr 1
    funext w
    congr 2
    ring
  rw [hMW]
  have hFint : Integrable F := by
    have h := RiemannHypothesis.PolyaKernel.polyaMellinIntegrable_holds (1 / 2 + z * I)
    unfold RiemannHypothesis.MellinIntegrable at h
    have heq : (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((1 / 2 + z * I - 1 / 2) * (w : ℂ))) = F := by
      funext w; rw [hFdef]; congr 2; ring
    rwa [heq] at h
  have hFneg_int :
      Integrable (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ))) := by
    have h := RiemannHypothesis.PolyaKernel.polyaMellinIntegrable_holds (1 / 2 - z * I)
    unfold RiemannHypothesis.MellinIntegrable at h
    have heq : (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((1 / 2 - z * I - 1 / 2) * (w : ℂ)))
        = (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ))) := by
      funext w; congr 2; ring
    rwa [heq] at h
  have hsplit : (∫ w : ℝ, F w)
      = (∫ w in Set.Iic (0 : ℝ), F w) + ∫ w in Set.Ioi (0 : ℝ), F w := by
    rw [← MeasureTheory.setIntegral_univ (f := F), ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hFint.integrableOn hFint.integrableOn
  rw [hsplit]
  have hreflect : (∫ w in Set.Iic (0 : ℝ), F w)
      = ∫ w in Set.Ioi (0 : ℝ), (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ)) := by
    have hcompneg := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at hcompneg
    rw [← hcompneg]
    congr 1
    funext x
    rw [hFdef]
    dsimp only
    rw [show ((-x : ℝ) : ℂ) = -(x : ℂ) from by push_cast; ring, polya_even x]
    congr 2
    ring
  rw [hreflect, ← MeasureTheory.integral_add hFneg_int.integrableOn hFint.integrableOn]
  have hcombine : (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ)) + F w)
      = fun w : ℝ => (Phi w : ℂ) * (2 * Complex.cos (z * (w : ℂ))) := by
    funext w
    rw [hFdef]
    dsimp only
    have h2c := Complex.two_cos (z * (w : ℂ))
    have he1 : Complex.exp ((z * (w : ℂ)) * I) = Complex.exp ((z * I) * (w : ℂ)) := by
      congr 1; ring
    have he2 : Complex.exp (-(z * (w : ℂ)) * I) = Complex.exp ((-(z * I)) * (w : ℂ)) := by
      congr 1; ring
    rw [he1, he2] at h2c
    rw [h2c]
    ring
  rw [hcombine]
  have hHz : H 0 z = ∫ u in Set.Ioi (0 : ℝ), (Phi u : ℂ) * Complex.cos (z * (u : ℂ)) := by
    unfold H
    congr 1
    funext u
    simp
  rw [hHz, show (fun w : ℝ => (Phi w : ℂ) * (2 * Complex.cos (z * (w : ℂ))))
      = fun w : ℝ => 2 * ((Phi w : ℂ) * Complex.cos (z * (w : ℂ))) from by
    funext w; ring]
  rw [MeasureTheory.integral_const_mul]

/-- **`H 0` is Pólya's integral**, hence `Ξ` up to the tree's normalisation. Stated against
`LeeYangBridge.Xi_line` through `PolyaKernel.PolyaTransform`
(`mellinWindow Φ ρ = ½ ξ ρ`, proved in `PolyaTransform.lean` as `polyaTransform_holds`).

**Statement change (reported):** the target argument is `Xi_line z`, not `Xi_line (z/2)` as
originally drafted. `mellinWindow g ρ` is a Laplace-type transform in the SAME frequency variable
`H` itself uses (`mellinWindow_Phi_eq_two_H`: `mellinWindow Φ (½+zI) = 2·H 0 z`, no `/2` appears
anywhere in that derivation), and `PolyaTransform` identifies `mellinWindow Φ ρ` with `½·ξ ρ` at
`ρ = ½+zI`, i.e. with `½·Xi_line z` by `Xi_line`'s own definition — so `2·H 0 z = ½·Xi_line z`,
`H 0 z = ¼·Xi_line z`. The constant is `c = 1/4`, DERIVED (not guessed) from
`mellinWindow_Phi_eq_two_H` and `hT`. -/
theorem H_zero_eq_XiLine (hT : PolyaTransform) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, H 0 z = c * RiemannHypothesis.LeeYangBridge.Xi_line z := by
  refine ⟨1 / 4, by norm_num, fun z => ?_⟩
  have hkey := (mellinWindow_Phi_eq_two_H z).symm.trans (hT (1 / 2 + z * I))
  have hXiline : RiemannHypothesis.LeeYangBridge.Xi_line z = RiemannHypothesis.Xi.xi (1 / 2 + z * I) :=
    rfl
  rw [hXiline]
  linear_combination hkey / 2

/-- **The door.** If `H 0` has only real zeros then the Riemann Hypothesis holds. Same route as
`LeeYangBridge.rh_of_leeYangRepresentation`: a nontrivial zero `ρ` of `ζ` gives `ξ ρ = 0`
(`Xi.xi_zero_iff`), hence `Xi_line w = 0` at `w := -I·(ρ-½)` (`affine_inverse`), hence
`H 0 w = 0` via `H_zero_eq_XiLine`'s constant `c ≠ 0`; `h` then forces `w.im = 0`, and
`affine_inverse_im` turns that into `ρ.re = ½`. -/
theorem rh_of_H_zero_real_rooted (hT : PolyaTransform)
    (h : ∀ z : ℂ, H 0 z = 0 → z.im = 0) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨c, _hc, hHXi⟩ := H_zero_eq_XiLine hT
  intro ρ hρ
  have hξ : RiemannHypothesis.Xi.xi ρ = 0 := (RiemannHypothesis.Xi.xi_zero_iff ρ).mpr hρ
  set w : ℂ := -I * (ρ - 1 / 2) with hwdef
  have hXiline : RiemannHypothesis.LeeYangBridge.Xi_line w = 0 := by
    unfold RiemannHypothesis.LeeYangBridge.Xi_line
    rw [hwdef, RiemannHypothesis.LeeYangBridge.affine_inverse]
    exact hξ
  have hHw : H 0 w = 0 := by rw [hHXi w, hXiline, mul_zero]
  have hwim : w.im = 0 := h w hHw
  have himeq := RiemannHypothesis.LeeYangBridge.affine_inverse_im ρ
  rw [← hwdef, hwim] at himeq
  linarith

/-! ## The constant `Λ`, and the two classical theorems, named -/

/-- The set of times at which the flow is real-rooted. -/
def RealRootedTimes : Set ℝ := {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0}

/-- **The de Bruijn–Newman constant** `Λ = inf {t : H t has only real zeros}`. -/
def Lambda : ℝ := sInf RealRootedTimes

/-- **de Bruijn 1950 — OPEN here.** `H t` has only real zeros for `t ≥ 1/2`. The classical proof
convolves with a Gaussian and uses that the Gaussian preserves the Laguerre–Pólya class; neither
half exists in any corpus. Named, not attempted. -/
def DeBruijnLargeTime : Prop := ∀ t : ℝ, 1 / 2 ≤ t → t ∈ RealRootedTimes

/-- **Newman 1976 — OPEN here.** Real-rootedness is upward closed in `t`. -/
def NewmanMonotone : Prop := ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → t₁ ∈ RealRootedTimes → t₂ ∈ RealRootedTimes

/-- Under Newman's monotonicity and de Bruijn's theorem, `RealRootedTimes` is the ray `[Λ, ∞)`
and `Λ ≤ 1/2`. -/
theorem lambda_le_half (hD : DeBruijnLargeTime) : Lambda ≤ 1 / 2 := by
  have hmem : (1 : ℝ) / 2 ∈ RealRootedTimes := hD (1 / 2) le_rfl
  unfold Lambda
  by_cases hbdd : BddBelow RealRootedTimes
  · exact csInf_le hbdd hmem
  · rw [Real.sInf_of_not_bddBelow hbdd]
    norm_num

/-- **`Λ ≤ 0` implies RH** (the direction that matters here): if the flow is already real-rooted
at time `0`, the door fires. Needs `0 ∈ RealRootedTimes`, which `Λ ≤ 0` gives under Newman's
monotonicity plus closedness of the ray.

**Statement change (reported):** the hypothesis `hclosed : IsClosed RealRootedTimes` is added,
per the dispatch's permitted fallback. `NewmanMonotone` (upward-closure) and `DeBruijnLargeTime`
(nonemptiness, via `1/2 ∈ RealRootedTimes`) alone give, for a set bounded below, that every `t`
STRICTLY above `Lambda` lies in `RealRootedTimes`; they do not by themselves put the infimum
`Lambda` ITSELF into the set when `Lambda = 0` exactly (the classical counterexample: the
upward-closed, bounded-below, nonempty-but-not-closed set `Set.Ioi 0` has `sInf = 0 ∉ Set.Ioi 0`).
Closedness (true classically: `RealRootedTimes` is the zero-set complement of an analytic family,
hence closed) rules this out via `IsClosed.csInf_mem`. The `BddBelow` case uses this; the
`¬BddBelow` case needs no extra hypothesis at all — `not_bddBelow_iff` at `x = 0` produces an
element of `RealRootedTimes` strictly below `0`, and `NewmanMonotone` closes it up to `0`
directly. -/
theorem rh_of_lambda_nonpos (hT : PolyaTransform) (hN : NewmanMonotone) (hD : DeBruijnLargeTime)
    (hclosed : IsClosed RealRootedTimes) (h : Lambda ≤ 0) :
    RiemannHypothesis.RiemannHypothesis := by
  have hmem_half : (1 : ℝ) / 2 ∈ RealRootedTimes := hD (1 / 2) le_rfl
  have hzero_mem : (0 : ℝ) ∈ RealRootedTimes := by
    by_cases hbdd : BddBelow RealRootedTimes
    · have hLmem : Lambda ∈ RealRootedTimes :=
        hclosed.csInf_mem ⟨(1 : ℝ) / 2, hmem_half⟩ hbdd
      exact hN Lambda 0 h hLmem
    · obtain ⟨s, hsmem, hslt⟩ := not_bddBelow_iff.mp hbdd 0
      exact hN s 0 hslt.le hsmem
  exact rh_of_H_zero_real_rooted hT hzero_mem

end

end RHClose.DeBruijnNewman
