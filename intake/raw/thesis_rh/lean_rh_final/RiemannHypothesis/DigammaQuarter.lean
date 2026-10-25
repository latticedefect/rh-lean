import RiemannHypothesis.ArchKernelZetaResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `DigammaQuarter` — Gauss's digamma value at `¼`, closing the archimedean-kernel socket

## Context

`RiemannHypothesis/ArchKernelZetaResidue.lean` named a precise missing link: Gauss's
classical digamma theorem `ψ(¼) = -γ - π/2 - 3 ln 2`, searched for (`digamma`, `1/4`,
`quarter`, `Gauss`) across `RiemannHypothesis/`, `ClassicalRH/`, `PrimeNumberTheoremAnd/`
and confirmed absent — the only hits are that file's own docstring naming the gap. It is
also not in Mathlib's `Digamma.lean` (`digamma_one_half` is there; `digamma` at `¼` is
not — `Digamma.lean`'s own `## TODO` still reads "Prove Gauss' integral representation of
the digamma function"). This file supplies the missing evaluation from two classical
functional equations already in Mathlib (`Complex.Gamma_mul_Gamma_add_half`, the
duplication formula, and `Complex.Gamma_mul_Gamma_one_sub`, the reflection formula), via
`logDeriv` (`Complex.digamma = logDeriv Complex.Gamma` definitionally), and then
discharges `ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter`
to close `archKernel_zero_closed` unconditionally.

## The two functional equations, taken at `s = ¼` through `logDeriv`

* **Duplication** (`Complex.Gamma_mul_Gamma_add_half`): `Γ(s)Γ(s+½) = Γ(2s)·2^(1-2s)·√π`.
  `logDeriv` of both sides as functions of `s`, evaluated at `s = ¼`, gives
  `ψ(¼) + ψ(¾) = 2ψ(½) - 2 ln 2` (`step1`), using Mathlib's own `Complex.digamma_one_half`.
* **Reflection** (`Complex.Gamma_mul_Gamma_one_sub`): `Γ(z)Γ(1-z) = π / sin(πz)`.
  `logDeriv` at `z = ¼` gives `ψ(¼) - ψ(¾) = -π` (`step2`), using
  `Real.sin_pi_div_four` / `Real.cos_pi_div_four` to evaluate `sin(π/4)`, `cos(π/4)`.

Adding `step1` and `step2` and halving gives `ψ(¼) = -γ - π/2 - 3 ln 2`
(`Complex.digamma_one_quarter`), whose real part (`Complex.digamma_one_quarter_re`) is
exactly the `hGauss` hypothesis the socket theorem is waiting for.
-/

namespace Complex

open Complex

-- The `DifferentiableAt.comp` calls below unify `Gamma ∘ (fun s => s + c)` against the
-- literal lambda `fun s => Gamma (s + c)` at a concrete `ℂ` numeral point (`1/4`); this
-- defeq check is slow (well past the default 200000 heartbeats, though it terminates) —
-- confirmed in isolation before writing this file, not a symptom of a bad proof.
set_option maxHeartbeats 1000000

/-! ### Nonvanishing / differentiability of `Γ` at `¼`, `¾`, `½` -/

private lemma ne_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -(m : ℂ) := by
  intro h
  have hre : s.re = -(m : ℝ) := by
    have := congrArg Complex.re h
    simpa using this
  have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  linarith

private lemma hpos14 : (0:ℝ) < (1/4 : ℂ).re := by norm_num
private lemma hpos34 : (0:ℝ) < (3/4 : ℂ).re := by norm_num
private lemma hpos12 : (0:ℝ) < (1/2 : ℂ).re := by norm_num

private lemma hne14 : ∀ m : ℕ, (1/4:ℂ) ≠ -(m:ℂ) := fun m => ne_neg_nat_of_re_pos hpos14 m
private lemma hne34 : ∀ m : ℕ, (3/4:ℂ) ≠ -(m:ℂ) := fun m => ne_neg_nat_of_re_pos hpos34 m
private lemma hne12 : ∀ m : ℕ, (1/2:ℂ) ≠ -(m:ℂ) := fun m => ne_neg_nat_of_re_pos hpos12 m

private lemma hdiff14 : DifferentiableAt ℂ Gamma (1/4:ℂ) := Complex.differentiableAt_Gamma _ hne14
private lemma hdiff34 : DifferentiableAt ℂ Gamma (3/4:ℂ) := Complex.differentiableAt_Gamma _ hne34
private lemma hdiff12 : DifferentiableAt ℂ Gamma (1/2:ℂ) := Complex.differentiableAt_Gamma _ hne12

private lemma hGne14 : Gamma (1/4:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos14
private lemma hGne34 : Gamma (3/4:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos34
private lemma hGne12 : Gamma (1/2:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hpos12

private lemma e34 : (1/4:ℂ) + 1/2 = 3/4 := by norm_num
private lemma e12 : (2:ℂ) * (1/4:ℂ) = 1/2 := by norm_num
private lemma e1m14 : (1:ℂ) - 1/4 = 3/4 := by norm_num

/-! ### Step 1 — duplication formula `Γ(s)Γ(s+½) = Γ(2s)·2^(1-2s)·√π`, `logDeriv` at `s = ¼` -/

private lemma step1_LHS :
    logDeriv (fun s : ℂ => Gamma s * Gamma (s + 1/2)) (1/4 : ℂ)
      = digamma (1/4:ℂ) + digamma (3/4:ℂ) := by
  have hg34 : DifferentiableAt ℂ Gamma ((1/4:ℂ)+1/2) := by rw [e34]; exact hdiff34
  have hinner : DifferentiableAt ℂ (fun s : ℂ => s + (1:ℂ)/2) (1/4:ℂ) := by fun_prop
  have hdiffcomp : DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1/2)) (1/4:ℂ) :=
    hg34.comp (1/4:ℂ) hinner
  rw [logDeriv_mul (1/4:ℂ) hGne14 (by rw [e34]; exact hGne34) hdiff14 hdiffcomp]
  have hp2 : logDeriv (fun s : ℂ => Gamma (s + 1/2)) (1/4:ℂ) = digamma (3/4:ℂ) := by
    have hcomp : (fun s : ℂ => Gamma (s + 1/2)) = Gamma ∘ (fun s : ℂ => s + 1/2) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun s : ℂ => s + 1/2) (x := (1/4:ℂ))
        hg34 (by fun_prop)
    rw [hcomp, hstep]
    have hd1 : deriv (fun s : ℂ => s + 1/2) (1/4:ℂ) = 1 := by simp
    rw [hd1, mul_one]
    have hpt : (fun s : ℂ => s + 1/2) (1/4:ℂ) = 3/4 := by norm_num
    rw [hpt]
    rfl
  rw [hp2]
  rfl

private lemma step1_RHS_part1 :
    logDeriv (fun s : ℂ => Gamma (2*s)) (1/4:ℂ) = 2 * digamma (1/2:ℂ) := by
  have hg12 : DifferentiableAt ℂ Gamma ((2:ℂ)*(1/4:ℂ)) := by rw [e12]; exact hdiff12
  have hcomp : (fun s : ℂ => Gamma (2*s)) = Gamma ∘ (fun s : ℂ => 2*s) := rfl
  have hstep := logDeriv_comp (f := Gamma) (g := fun s : ℂ => 2*s) (x := (1/4:ℂ))
      hg12 (by fun_prop)
  rw [hcomp, hstep]
  have hd1 : deriv (fun s : ℂ => 2*s) (1/4:ℂ) = 2 := by
    have h := ((hasDerivAt_id (1/4:ℂ)).const_mul (2:ℂ)).deriv
    simpa using h
  rw [hd1]
  have hpt : (fun s : ℂ => 2*s) (1/4:ℂ) = 1/2 := by norm_num
  rw [hpt]
  show digamma (1/2:ℂ) * 2 = 2 * digamma (1/2:ℂ)
  ring

private lemma step1_RHS_part2 :
    logDeriv (fun s : ℂ => (2:ℂ)^(1 - 2*s)) (1/4:ℂ) = -2 * Complex.log 2 := by
  have hlin : HasDerivAt (fun s : ℂ => 1 - 2*s) (-2 : ℂ) (1/4:ℂ) := by
    simpa using ((hasDerivAt_id (1/4:ℂ)).const_mul (2:ℂ)).const_sub (1:ℂ)
  have hcpow : HasDerivAt (fun s : ℂ => (2:ℂ)^(1 - 2*s))
      ((2:ℂ)^(1 - 2*(1/4:ℂ)) * Complex.log 2 * (-2)) (1/4:ℂ) :=
    hlin.const_cpow (Or.inl two_ne_zero)
  rw [logDeriv_apply, hcpow.deriv]
  have hne : (2:ℂ)^(1 - 2*(1/4:ℂ)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  field_simp

private lemma hne_pow14 : (2:ℂ)^(1 - 2*(1/4:ℂ)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)

private lemma hdiff_pow : DifferentiableAt ℂ (fun s : ℂ => (2:ℂ)^(1 - 2*s)) (1/4:ℂ) := by
  have hlin : HasDerivAt (fun s : ℂ => 1 - 2*s) (-2 : ℂ) (1/4:ℂ) := by
    simpa using ((hasDerivAt_id (1/4:ℂ)).const_mul (2:ℂ)).const_sub (1:ℂ)
  exact (hlin.const_cpow (Or.inl two_ne_zero)).differentiableAt

private lemma hdiff_Gamma2s : DifferentiableAt ℂ (fun s : ℂ => Gamma (2*s)) (1/4:ℂ) := by
  have hg12 : DifferentiableAt ℂ Gamma ((2:ℂ)*(1/4:ℂ)) := by rw [e12]; exact hdiff12
  have hinner : DifferentiableAt ℂ (fun s : ℂ => (2:ℂ) * s) (1/4:ℂ) := by fun_prop
  exact hg12.comp (1/4:ℂ) hinner

private lemma hGne_Gamma2s : Gamma ((2:ℂ)*(1/4:ℂ)) ≠ 0 := by rw [e12]; exact hGne12

private lemma hπne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
  have : (0:ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  exact_mod_cast this.ne'

private lemma step1_RHS :
    logDeriv (fun s : ℂ => Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * ↑(Real.sqrt Real.pi)) (1/4:ℂ)
      = 2 * digamma (1/2:ℂ) - 2 * Complex.log 2 := by
  rw [logDeriv_mul_const _ _ hπne,
      logDeriv_mul (1/4:ℂ) hGne_Gamma2s hne_pow14 hdiff_Gamma2s hdiff_pow,
      step1_RHS_part1, step1_RHS_part2]
  ring

private lemma hfun1_eq :
    (fun s : ℂ => Gamma s * Gamma (s + 1/2))
      = (fun s : ℂ => Gamma (2*s) * (2:ℂ)^(1-2*s) * ↑(Real.sqrt Real.pi)) :=
  funext Complex.Gamma_mul_Gamma_add_half

private lemma step1 :
    digamma (1/4:ℂ) + digamma (3/4:ℂ) = 2 * digamma (1/2:ℂ) - 2 * Complex.log 2 := by
  have hpt : logDeriv (fun s : ℂ => Gamma s * Gamma (s + 1/2)) (1/4:ℂ)
      = logDeriv (fun s : ℂ => Gamma (2*s) * (2:ℂ)^(1-2*s) * ↑(Real.sqrt Real.pi)) (1/4:ℂ) := by
    rw [hfun1_eq]
  rw [step1_LHS] at hpt
  rw [step1_RHS] at hpt
  exact hpt

/-! ### Step 2 — reflection formula `Γ(z)Γ(1-z) = π / sin(πz)`, `logDeriv` at `z = ¼` -/

private lemma hcast : (Real.pi : ℂ) * (1/4:ℂ) = ((Real.pi/4 : ℝ) : ℂ) := by
  push_cast; ring

private lemma hsin_ne : Complex.sin ((Real.pi:ℂ) * (1/4:ℂ)) ≠ 0 := by
  rw [hcast, ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have : (0:ℝ) < Real.sqrt 2 / 2 := by positivity
  exact_mod_cast this.ne'

private lemma hlogDeriv_sin_pt :
    logDeriv Complex.sin ((Real.pi:ℂ) * (1/4:ℂ)) = 1 := by
  rw [logDeriv_apply, (Complex.hasDerivAt_sin _).deriv, hcast, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  norm_cast
  field_simp

private lemma step2_LHS :
    logDeriv (fun z : ℂ => Gamma z * Gamma (1 - z)) (1/4:ℂ)
      = digamma (1/4:ℂ) - digamma (3/4:ℂ) := by
  have hg34 : DifferentiableAt ℂ Gamma ((1:ℂ) - 1/4) := by rw [e1m14]; exact hdiff34
  have hinner : DifferentiableAt ℂ (fun z : ℂ => (1:ℂ) - z) (1/4:ℂ) := by fun_prop
  have hdiffcomp : DifferentiableAt ℂ (fun z : ℂ => Gamma (1 - z)) (1/4:ℂ) :=
    hg34.comp (1/4:ℂ) hinner
  rw [logDeriv_mul (1/4:ℂ) hGne14 (by rw [e1m14]; exact hGne34) hdiff14 hdiffcomp]
  have hp2 : logDeriv (fun z : ℂ => Gamma (1 - z)) (1/4:ℂ) = -digamma (3/4:ℂ) := by
    have hcomp : (fun z : ℂ => Gamma (1 - z)) = Gamma ∘ (fun z : ℂ => (1:ℂ) - z) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun z : ℂ => (1:ℂ) - z) (x := (1/4:ℂ))
        hg34 (by fun_prop)
    rw [hcomp, hstep]
    have hd1 : deriv (fun z : ℂ => (1:ℂ) - z) (1/4:ℂ) = -1 := by
      have h := ((hasDerivAt_id (1/4:ℂ)).const_sub (1:ℂ)).deriv
      simpa using h
    rw [hd1]
    have hpt : (fun z : ℂ => (1:ℂ) - z) (1/4:ℂ) = 3/4 := by norm_num
    rw [hpt]
    show digamma (3/4:ℂ) * (-1) = -digamma (3/4:ℂ)
    ring
  rw [hp2]
  show digamma (1/4:ℂ) + (-digamma (3/4:ℂ)) = digamma (1/4:ℂ) - digamma (3/4:ℂ)
  ring

private lemma step2_RHS :
    logDeriv (fun z : ℂ => (Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ) * z)) (1/4:ℂ) = -(Real.pi:ℂ) := by
  have hπne : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdconst : DifferentiableAt ℂ (fun _ : ℂ => (Real.pi:ℂ)) (1/4:ℂ) := by fun_prop
  have hdsin : DifferentiableAt ℂ (fun z : ℂ => Complex.sin ((Real.pi:ℂ)*z)) (1/4:ℂ) := by fun_prop
  rw [logDeriv_div (1/4:ℂ) hπne hsin_ne hdconst hdsin]
  have hconst0 : logDeriv (fun _ : ℂ => (Real.pi:ℂ)) (1/4:ℂ) = 0 := by
    rw [logDeriv_apply]; simp
  rw [hconst0]
  have hsinstep : logDeriv (fun z : ℂ => Complex.sin ((Real.pi:ℂ)*z)) (1/4:ℂ) = (Real.pi:ℂ) := by
    have hcomp : (fun z : ℂ => Complex.sin ((Real.pi:ℂ)*z))
        = Complex.sin ∘ (fun z : ℂ => (Real.pi:ℂ)*z) := rfl
    have hstep := logDeriv_comp (f := Complex.sin) (g := fun z : ℂ => (Real.pi:ℂ)*z) (x := (1/4:ℂ))
        (Complex.differentiableAt_sin) (by fun_prop)
    rw [hcomp, hstep]
    have hd1 : deriv (fun z : ℂ => (Real.pi:ℂ)*z) (1/4:ℂ) = (Real.pi:ℂ) := by
      have h := ((hasDerivAt_id (1/4:ℂ)).const_mul (Real.pi:ℂ)).deriv
      simpa using h
    rw [hd1]
    have hpt : (fun z : ℂ => (Real.pi:ℂ)*z) (1/4:ℂ) = (Real.pi:ℂ)*(1/4:ℂ) := rfl
    rw [hpt, hlogDeriv_sin_pt]
    ring
  rw [hsinstep]
  ring

private lemma hfun2_eq :
    (fun z : ℂ => Gamma z * Gamma (1 - z))
      = (fun z : ℂ => (Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ) * z)) :=
  funext Complex.Gamma_mul_Gamma_one_sub

private lemma step2 :
    digamma (1/4:ℂ) - digamma (3/4:ℂ) = -(Real.pi:ℂ) := by
  have hpt : logDeriv (fun z : ℂ => Gamma z * Gamma (1 - z)) (1/4:ℂ)
      = logDeriv (fun z : ℂ => (Real.pi:ℂ) / Complex.sin ((Real.pi:ℂ) * z)) (1/4:ℂ) := by
    rw [hfun2_eq]
  rw [step2_LHS] at hpt
  rw [step2_RHS] at hpt
  exact hpt

/-! ### Combine: `ψ(¼) = -γ - π/2 - 3 ln 2` -/

/-- **Gauss's digamma theorem at `¼`.** Classical (duplication + reflection, both at
`s = ¼`, through `logDeriv`); NOT previously in Mathlib or in this project
(`RiemannHypothesis/ArchKernelZetaResidue.lean` names exactly this gap). -/
theorem digamma_one_quarter :
    Complex.digamma (1 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - (Real.pi : ℂ) / 2 - 3 * Complex.log 2 := by
  have h1 := step1
  have h2 := step2
  rw [Complex.digamma_one_half] at h1
  linear_combination (h1 + h2) / 2

/-- Real-part corollary of `digamma_one_quarter` — exactly the `hGauss` hypothesis of
`RiemannHypothesis.ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter`. -/
theorem digamma_one_quarter_re :
    (Complex.digamma (1 / 4 : ℂ)).re =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  rw [digamma_one_quarter]
  have h2 : Complex.log (2:ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
  have hrw : (-(Real.eulerMascheroniConstant:ℂ) - (Real.pi:ℂ)/2 - 3 * Complex.log 2)
      = (((-Real.eulerMascheroniConstant - Real.pi/2 - 3*Real.log 2 : ℝ)):ℂ) := by
    rw [h2]; push_cast; ring
  rw [hrw, Complex.ofReal_re]

end Complex

namespace RiemannHypothesis

/-- **The archimedean kernel at `τ = 0`, closed unconditionally.** Discharges
`ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter` with
`Complex.digamma_one_quarter_re`, so `archKernel 0` and ζ's residue constant at `s = 1`
share exactly `Real.eulerMascheroniConstant` — no hypothesis left. -/
theorem archKernel_zero_closed :
    archKernel 0 =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 - Real.log Real.pi :=
  ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter
    Complex.digamma_one_quarter_re

end RiemannHypothesis
