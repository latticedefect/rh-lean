-- VENDORED from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e): the module laid out at Gate A as Plans.Nov02.DigammaQuarter, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit27. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_hasSum_t0
import Theorems.Thm_RH_Thesis_CC_hasSum_arch

/-!
# Gauss's `ψ(¼) = −γ − π/2 − 3 log 2` and the exact `k(0)` (2026-11-02)

Tom: "so do you deploy a sonnet to fix all of them" (item B1 of the digamma bypasses, `digamma_harmonics/MAP.md`: "Gauss `ψ(¼)` ... exact
`k(0) = −γ − π/2 − 3 log 2 − log π ≈ −5.3722` replaces `−5.39`"; ranked #4).

Port (copy-and-fix) of the thesis's `lean_rh_final/RiemannHypothesis/DigammaQuarter.lean` (293 lines, pure trio; intake copy
`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/DigammaQuarter.lean`) to the pin. Changes: the declarations move from `namespace Complex` to
`RH.Plans.DigammaFix.DigammaQuarter` (so they cannot clash with a later Mathlib `Complex.digamma_one_quarter_vendored`), the thesis imports
(`ArchKernelZetaResidue`) are replaced by the DAG's `Definitions.Def_RH_Thesis_WeilForm` and the sealed `hasSum_t0`, `hasSum_arch`. The proof of the
Gauss value is unchanged: `logDeriv` of the duplication formula `Γ(s)Γ(s+½) = Γ(2s) 2^{1−2s} √π` and of the reflection formula
`Γ(z)Γ(1−z) = π/sin πz`, both at the point `¼`, plus Mathlib's `digamma_one_half`. Intake file, not built; checked with the lean-lsp tools only.

## What is proved (axioms: `propext`, `Classical.choice`, `Quot.sound` only)

* `digamma_one_quarter_vendored : ψ(¼) = −γ − π/2 − 3 log 2` (in `ℂ`) and `digamma_one_quarter_re_vendored` (real part).
* `digamma_one_quarter_sub_three_quarters_vendored : ψ(¼) − ψ(¾) = −π` (reflection step) and
  `digamma_one_quarter_add_three_quarters_vendored : ψ(¼) + ψ(¾) = 2ψ(½) − 2 log 2` (duplication step).
* `archKernel_zero_closed_vendored : archKernel 0 = −γ − π/2 − 3 log 2 − log π` (the DAG's `RH.Thesis.archKernel`).
* `archKernel_zero_add_gamma_vendored : archKernel 0 + log π + γ = −π/2 − 3 log 2` (the γ-free form: the sealed series `Σ t0 n` of `hasSum_t0` is
  exactly `−π/2 − 3 log 2`), `tsum_t0_vendored : ∑' n, t0 n = −π/2 − 3 log 2`, and `hasSum_t0_closed_vendored`.
* Numerics: `archKernel_zero_gt_sharp_vendored : −5.381 < archKernel 0` (sealed: `archKernel_zero_gt2 : −5.39 < archKernel 0`) and
  `archKernel_zero_lt_sharp_vendored : archKernel 0 < −5.356`; true value `−5.3722…`.

## Honest size of the numeric gain

The closed form is exact; the numeric interval `(−5.381, −5.356)` is limited not by the digamma but by Mathlib's constants: `γ < 0.5851` comes
from `H₆₄ − log 64` (`eulerMascheroniConstant_lt_eulerMascheroniSeq'`, error `1/(2·64)`), `γ > 0.5615` from `H₃₁ − log 32`. So the lower bound
improves on the sealed `−5.39` by only `0.009`; the MAP's "slack 0.018" is not fully recovered (a better `γ` interval needs a larger harmonic
number or an Euler–Maclaurin step for `γ`, neither of which is in Mathlib). The exact `archKernel 0` is what lets any consumer use `γ`
symbolically (`γ`-free statements, `archKernel_zero_add_gamma_vendored`).
-/

namespace RH.Plans.DigammaFix.DigammaQuarter

open Complex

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
    DifferentiableAt.comp (g := Gamma) (f := fun s : ℂ => s + (1:ℂ)/2) (1/4:ℂ) hg34 hinner
  have hG2 : Gamma ((1/4:ℂ) + 1/2) ≠ 0 := by rw [e34]; exact hGne34
  rw [logDeriv_mul (1/4:ℂ) hGne14 hG2 hdiff14 hdiffcomp]
  have hp2 : logDeriv (fun s : ℂ => Gamma (s + 1/2)) (1/4:ℂ) = digamma (3/4:ℂ) := by
    have hcomp : (fun s : ℂ => Gamma (s + 1/2)) = Gamma ∘ (fun s : ℂ => s + 1/2) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun s : ℂ => s + 1/2) (x := (1/4:ℂ))
        hg34 (by fun_prop)
    rw [hcomp, hstep]
    have hd1 : deriv (fun s : ℂ => s + 1/2) (1/4:ℂ) = 1 := by simp
    rw [hd1, mul_one, e34]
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
  rw [hd1, e12]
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
  exact DifferentiableAt.comp (g := Gamma) (f := fun s : ℂ => (2:ℂ) * s) (1/4:ℂ) hg12 hinner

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
    DifferentiableAt.comp (g := Gamma) (f := fun z : ℂ => (1:ℂ) - z) (1/4:ℂ) hg34 hinner
  rw [logDeriv_mul (1/4:ℂ) hGne14 (by rw [e1m14]; exact hGne34) hdiff14 hdiffcomp]
  have hp2 : logDeriv (fun z : ℂ => Gamma (1 - z)) (1/4:ℂ) = -digamma (3/4:ℂ) := by
    have hcomp : (fun z : ℂ => Gamma (1 - z)) = Gamma ∘ (fun z : ℂ => (1:ℂ) - z) := rfl
    have hstep := logDeriv_comp (f := Gamma) (g := fun z : ℂ => (1:ℂ) - z) (x := (1/4:ℂ))
        hg34 (by fun_prop)
    rw [hcomp, hstep]
    have hd1 : deriv (fun z : ℂ => (1:ℂ) - z) (1/4:ℂ) = -1 := by
      have h := ((hasDerivAt_id (1/4:ℂ)).const_sub (1:ℂ)).deriv
      simpa using h
    rw [hd1, e1m14]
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
    rw [hd1, hlogDeriv_sin_pt]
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
theorem digamma_one_quarter_vendored :
    Complex.digamma (1 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - (Real.pi : ℂ) / 2 - 3 * Complex.log 2 := by
  have h1 := step1
  have h2 := step2
  rw [Complex.digamma_one_half] at h1
  linear_combination (h1 + h2) / 2

/-- Real-part corollary of `digamma_one_quarter_vendored` — exactly the `hGauss` hypothesis of
`RiemannHypothesis.ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter`. -/
theorem digamma_one_quarter_re_vendored :
    (Complex.digamma (1 / 4 : ℂ)).re =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  rw [digamma_one_quarter_vendored]
  have h2 : Complex.log (2:ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
  have hrw : (-(Real.eulerMascheroniConstant:ℂ) - (Real.pi:ℂ)/2 - 3 * Complex.log 2)
      = (((-Real.eulerMascheroniConstant - Real.pi/2 - 3*Real.log 2 : ℝ)):ℂ) := by
    rw [h2]; push_cast; ring
  rw [hrw, Complex.ofReal_re]


/-- `ψ(¼) − ψ(¾) = −π` (the reflection step; `Re ψ(¼+iy) − Re ψ(¾+iy) = −π sech(2πy)` at `y = 0`). -/
theorem digamma_one_quarter_sub_three_quarters_vendored :
    digamma (1/4:ℂ) - digamma (3/4:ℂ) = -(Real.pi:ℂ) := step2

/-- `ψ(¼) + ψ(¾) = 2ψ(½) − 2 log 2` (the duplication step). -/
theorem digamma_one_quarter_add_three_quarters_vendored :
    digamma (1/4:ℂ) + digamma (3/4:ℂ) = 2 * digamma (1/2:ℂ) - 2 * Complex.log 2 := step1

/-- **The archimedean kernel at `τ = 0`, closed.** `k(0) = Re ψ(¼) − log π = −γ − π/2 − 3 log 2 − log π` (`≈ −5.3722`). -/
theorem archKernel_zero_closed_vendored :
    RH.Thesis.archKernel 0 =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 - Real.log Real.pi := by
  unfold RH.Thesis.archKernel
  have : (1 / 4 + ((0 : ℝ) : ℂ) / 2 * Complex.I) = (1 / 4 : ℂ) := by simp
  rw [this, digamma_one_quarter_re_vendored]

/-- The γ-free form: `k(0) + log π + γ = −π/2 − 3 log 2`. -/
theorem archKernel_zero_add_gamma_vendored :
    RH.Thesis.archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant
      = -(Real.pi / 2) - 3 * Real.log 2 := by
  rw [archKernel_zero_closed_vendored]; ring

/-- The sealed series for `k(0) + log π + γ` has the closed value `−π/2 − 3 log 2`. -/
theorem hasSum_t0_closed_vendored :
    HasSum RH.Thesis.CC.t0 (-(Real.pi / 2) - 3 * Real.log 2) := by
  have h := RH.Thesis.CC.hasSum_t0
  rwa [archKernel_zero_add_gamma_vendored] at h

/-- `∑ₙ (1/(n+1) − 1/(n+¼)) = −π/2 − 3 log 2`. -/
theorem tsum_t0_vendored : ∑' n : ℕ, RH.Thesis.CC.t0 n = -(Real.pi / 2) - 3 * Real.log 2 :=
  hasSum_t0_closed_vendored.tsum_eq

/-! ### Numerics for `k(0)` -/

private lemma log_pi_lt_vendored : Real.log Real.pi < 1.1448 := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.1448 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [Nat.factorial] at h2
  have h3 : Real.exp 1.1448 = Real.exp 1 * Real.exp 0.1448 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have h4 := Real.pi_lt_d4
  nlinarith [Real.exp_pos 0.1448, Real.exp_pos 1]

private lemma log_pi_gt : (1.1446 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have hb := Real.exp_bound (x := (0.1446 : ℝ)) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp 1.1446 = Real.exp 1 * Real.exp 0.1446 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  have hab := (abs_le.mp hb).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hab
  norm_num [abs_of_pos] at hab
  have h4 := Real.pi_gt_d4
  nlinarith [Real.exp_pos 0.1446, Real.exp_pos 1]

private lemma euler_lt : Real.eulerMascheroniConstant < 0.5851 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have hl : (64 : ℝ) = 2 ^ 6 := by norm_num
  have hlog : Real.log 64 = 6 * Real.log 2 := by rw [hl, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have hH : ((harmonic 64 : ℚ) : ℝ) < 47439 / 10000 := by
    have h' : (harmonic 64 : ℚ) < 47439 / 10000 := by
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have h'' := (Rat.cast_lt (K := ℝ)).mpr h'
    push_cast at h''
    exact h''
  unfold Real.eulerMascheroniSeq' at h
  simp only [if_neg (by norm_num : (64 : ℕ) ≠ 0)] at h
  push_cast at h
  rw [hlog] at h
  norm_num at h2 ⊢
  linarith

private lemma euler_gt_vendored : (0.5615 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have hseq_eq : Real.eulerMascheroniSeq 31 = ((harmonic 31 : ℚ) : ℝ) - Real.log 32 := by
    unfold Real.eulerMascheroniSeq
    norm_num
  have hharm : ((harmonic 31 : ℚ) : ℝ) = 290774257297357 / 72201776446800 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog2U : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [hseq_eq, hlog32, hharm] at hseq
  norm_num at hlog2U ⊢
  linarith

/-- **Sharper lower bound:** `−5.381 < k(0)` (sealed: `−5.39`; true `−5.3722`). -/
theorem archKernel_zero_gt_sharp_vendored : (-5.381 : ℝ) < RH.Thesis.archKernel 0 := by
  rw [archKernel_zero_closed_vendored]
  have hg := euler_lt
  have hp := log_pi_lt_vendored
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpi := Real.pi_lt_d4
  norm_num at hg hp h2 hpi ⊢
  linarith

/-- **Upper bound:** `k(0) < −5.356` (true `−5.3722`). -/
theorem archKernel_zero_lt_sharp_vendored : RH.Thesis.archKernel 0 < (-5.356 : ℝ) := by
  rw [archKernel_zero_closed_vendored]
  have hg := euler_gt_vendored
  have hp := log_pi_gt
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpi := Real.pi_gt_d4
  norm_num at hg hp h2 hpi ⊢
  linarith

end RH.Plans.DigammaFix.DigammaQuarter
