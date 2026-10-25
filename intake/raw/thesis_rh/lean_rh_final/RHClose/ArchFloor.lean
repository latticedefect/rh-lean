/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.CombTelescope
import RHClose.CombCeiling
import RiemannHypothesis.DigammaQuarter
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# `RHClose.ArchFloor` — the TRUE ORDER of the archimedean floor

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## THE QUESTION AND THE ANSWER

`inf { levyEnergy g / mass g : IsWindow x g, mass g ≠ 0 }` — called `archFloor x` here — is the
best archimedean floor per unit mass available at width `x`. The answer proved below:

**IT DECAYS, AND THE ORDER IS EXACTLY `(log x)^{-2}`.**

* `archFloor_ge` — `64 e^{-2}/(log x + 4)^2 ≤ archFloor x` for every `x > 1` (constant
  `64 e^{-2} = 8.66145812…`).
* `exists_archFloor_le` — there is a finite constant `C` with `archFloor x ≤ C/(log x)^2` for
  every `x > 1`.

So `archFloor x = Θ((log x)^{-2})`, and in particular `archFloor x → 0`. It is NOT bounded below
by any positive constant (`no_constant_archFloor`), hence never exceeds `|archKernel 0|`; beyond
an explicit width the archimedean side cannot pay the digamma constant at all
(`exists_width_arch_deficit`, `full_recovery_fails_at_true_floor`). Combined with
`CombTelescope.fullRecoveryFloor_neg` (even FULL recovery of the prime comb leaves `A_k + k(0)`,
with `A_k < 4` against `−k(0) ≈ 5.3722`) this closes the ground-state-floor family: the prime
side was never the obstruction, and the archimedean side has no constant to give.

## The search actually run for this file (terms shown)

`grep -rn "levyEnergy"` across `RiemannHypothesis/`, `RHClose/`, `ClassicalRH/`,
`PrimeNumberTheoremAnd/`: every occurrence is a LOWER bound or a nonnegativity
(`levyTerm_nonneg`, `arch_ge_k0`, `LevyFloor.levyEnergy_ge`, `GroundEnergyFloor.*`); **no upper
bound on `levyEnergy` exists anywhere in the three corpora**, and no Rayleigh quotient of the
archimedean term alone is ever formed — confirmed absent, hence Part 2 below. `grep -rn -i
"poincare|poincaré|uncertainty|rayleigh|first eigenvalue|dirichlet eigenvalue"` across all four
trees and `SpherePacking/`: the only hits are `Prelude`/`Contour` files of the d8/d24 magic
function (Poincaré series of modular forms — unrelated to a Poincaré inequality). `grep -rn
"ContDiffBump"`: the only window families in the tree are `WeilForm.exists_window` and
`KappaNoncollapsing.rayleighSet_nonempty` (radii `log x/8, log x/4`), both used for NON-VACUITY
only, never as a trial family whose energy is estimated — so the stretched family and its
scaling laws are new here. `archFloor`, `levyRayleighSet`, `stretchAt`, `expMoment`, `cubeSum`
→ 0 hits each.

The reductions this file STANDS ON, none reproved:

* `RHClose/GroundEnergyFloor.lean` — `jump`, `jump_eq` (`‖g − g(·+a)‖² = 2‖g‖² − 2A_g(a)`, THE
  identity Part 2 scales), `mass_sub_autocorr_ge`, `levyTerm_zero_ge_shift`, and the `k = ⌈log
  x/4⌉` optimisation of `groundEnergy_ge_logSquareFloor` reused verbatim for Part 1.
* `RiemannHypothesis/LevyEnergy.lean` — `levyTerm`, `levyEnergy`, `levyTerm_nonneg`,
  `sq_sub_autocorr_nonneg`.
* `RHClose/LevyFloor.lean` — `summable_levyTerm`, `integrable_levy_integrand`.
* `RiemannHypothesis/KappaNoncollapsing.lean` — `mass`, `mass_nonneg`, and the bump-window
  construction of `rayleighSet_nonempty`.
* `RHClose/CombCeiling.lean` — `abs_autocorr_le` (the two-sided ceiling, for the large-shift
  half of `exists_bump_jump_bound`).
* `RiemannHypothesis/DigammaQuarter.lean` — `archKernel_zero_closed` (`k(0) = −γ − π/2 − 3log2 −
  log π`, EXACT), with Mathlib's `Real.one_half_lt_eulerMascheroniConstant`, `Real.pi_gt_d2`,
  `Real.log_two_gt_d9`. **`archKernel 0 ≤ −4` is therefore DISCHARGED here, not assumed**: the
  named hypothesis carried by `GroundEnergyFloor.logSquareFloor_neg` (`k(0) ≤ −2`) and
  `CombTelescope.fullRecoveryFloor_neg` (`k(0) ≤ −4`) is proved as `archKernel_zero_lt_neg_four`.
* Mathlib — `ContDiffBump`, `lipschitzWith_of_nnnorm_deriv_le`,
  `HasCompactSupport.exists_bound_of_continuous`, `Measure.integral_comp_mul_left`,
  `integral_comp_mul_left_Ioi`, `integrableOn_rpow_mul_exp_neg_mul_rpow`,
  `norm_setIntegral_le_of_norm_le_const`,
  `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`.

## The two mechanisms

**Lower (Part 1), from the tree's own engine.** `mass_sub_autocorr_ge` gives `‖g‖² − A_g(u) ≥
‖g‖²/k²` whenever `k·u > log x`; integrating the `n = 0` Lévy term over that ray and taking
`k = ⌈log x/4⌉` gives `64e^{-2}/(log x + 4)^2` per unit mass. This is the positive part of
`groundEnergy_ge_logSquareFloor`, isolated from `κ(x)` and from the pole and comb terms for the
first time.

**Upper (Part 2), new.** Stretch one fixed bump to the full window width: `stretchAt x (w) =
φ(w / log x)` with `φ` supported in `[−1/2, 1/2]`. Two exact scaling laws — `mass_stretchAt`
(`‖g‖² = L‖φ‖²`) and `jump_stretchAt` (`jump g u = L · jump φ (u/L)`, `L = log x`) — plus one
Lipschitz estimate `jump φ s ≤ M s²` turn the Lévy integrand into `M u²/(2L)`, so every
`levyTerm` is `≤ M·Γ(3)/(L·(2n+½)³)` and the whole series is `≤ M·Γ(3)·ζ-type-sum / L`. Against
mass `L‖φ‖²` the quotient is `C/L²`. **The stretched window is exactly the minimiser the
uncertainty principle predicts**: spreading in `w` concentrates `ĝ` at `τ ~ 1/L`, where
`archKernel τ − archKernel 0 ≈ ζ(3,¼)τ²/4` is quadratically small.

## HONEST SCOPE — what this does NOT say

`GroundState.energy = 2M₀² + levyEnergy + combEnergy`. This file measures the MIDDLE term only,
which is what every floor in the tree (`LevyFloor`, `GroundEnergyFloor`, `CombTelescope`) keeps
after discarding `2M₀² ≥ 0`. On the minimising family the pole square does NOT decay — a
stretched window has `M₀(g) = ∫φ(w/L)e^{−w/2}dw`, dominated by the left edge `w ≈ −L/2`, so
`2M₀²/‖g‖²` GROWS. Tier: the decay of the archimedean quotient is Theorem-grade (below); the
statement that the pole term rescues nothing is NOT proved here and is not claimed — what is
proved is that the family of bounds which discard it is finished.

Nothing assumes RH, `StabilityHypothesis`, `SharpGap`, `PolyaGap`, `GroundStateBound` or any
equivalent, transiently or otherwise. No new `axiom`, no `native_decide`, no `admit`.
-/

namespace RHClose.ArchFloor

open RiemannHypothesis RiemannHypothesis.LevyEnergy RiemannHypothesis.KappaNoncollapsing
open RHClose.GroundEnergyFloor
open MeasureTheory

noncomputable section

/-! ## Part 0 — the archimedean Rayleigh quotient and its infimum -/

/-- The Rayleigh set of the **archimedean jump energy** at level `x`: the values
`levyEnergy g / mass g` over nonzero-mass windows. The tree's `KappaNoncollapsing.rayleighSet`
is the same construction for the FULL Weil form; this one isolates the archimedean leg. -/
def levyRayleighSet (x : ℝ) : Set ℝ :=
  {q | ∃ g : ℝ → ℝ, IsWindow x g ∧ mass g ≠ 0 ∧ q = levyEnergy g / mass g}

/-- **The archimedean floor at level `x`** — the object the whole dispatch is about. -/
def archFloor (x : ℝ) : ℝ := sInf (levyRayleighSet x)

/-- The archimedean Rayleigh set is nonempty (the bump window of
`KappaNoncollapsing.rayleighSet_nonempty`). -/
theorem levyRayleighSet_nonempty {x : ℝ} (hx : 1 < x) : (levyRayleighSet x).Nonempty := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hrin : (0 : ℝ) < Real.log x / 8 := by linarith
  have hlt : Real.log x / 8 < Real.log x / 4 := by linarith
  set f : ContDiffBump (0 : ℝ) := ⟨Real.log x / 8, Real.log x / 4, hrin, hlt⟩ with hf
  have hwin : IsWindow x (⇑f) := ⟨f.contDiff, f.neg, fun w hw => by
    refine f.zero_of_le_dist ?_
    show Real.log x / 4 ≤ dist w (0 : ℝ)
    rw [Real.dist_eq, sub_zero]
    linarith⟩
  have hf0pos : 0 < f 0 := f.pos_of_mem_ball (by
    show (0 : ℝ) ∈ Metric.ball (0 : ℝ) (Real.log x / 4)
    rw [Metric.mem_ball, dist_self]
    linarith)
  have hcomp : HasCompactSupport (⇑f) := f.hasCompactSupport
  have heq : (fun w => (⇑f : ℝ → ℝ) w ^ 2) = (⇑f) * (⇑f) := by
    funext w; rw [Pi.mul_apply, sq]
  have hcomp2 : HasCompactSupport (fun w => (⇑f : ℝ → ℝ) w ^ 2) := by
    rw [heq]; exact hcomp.mul_right
  have hmass_pos : 0 < mass (⇑f) :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (f.continuous.pow 2) hcomp2 (fun w => sq_nonneg _) (pow_ne_zero 2 hf0pos.ne')
  exact ⟨levyEnergy (⇑f) / mass (⇑f), (⇑f), hwin, hmass_pos.ne', rfl⟩

/-- Every archimedean Rayleigh quotient is `≥ 0`: `levyTerm_nonneg` termwise. -/
theorem levyRayleighSet_bddBelow {x : ℝ} (hx : 1 < x) : BddBelow (levyRayleighSet x) := by
  refine ⟨0, ?_⟩
  rintro q ⟨g, hg, hm, rfl⟩
  have hE : 0 ≤ levyEnergy g := tsum_nonneg fun n => levyTerm_nonneg x hx g hg n
  exact div_nonneg hE (mass_nonneg g)

theorem archFloor_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ archFloor x := by
  refine le_csInf (levyRayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  have hE : 0 ≤ levyEnergy g := tsum_nonneg fun n => levyTerm_nonneg x hx g hg n
  exact div_nonneg hE (mass_nonneg g)

/-! ## Part 1 — the lower bound `64e^{-2}/(log x + 4)²`, from the tree's own engine -/

/-- **The telescoped floor, per unit mass.** `GroundEnergyFloor.levyTerm_zero_ge_shift` at
`k = ⌈log x/4⌉`, divided by the mass: the positive part of `groundEnergy_ge_logSquareFloor`,
isolated from `κ(x)` and from the pole and comb terms. -/
theorem levy_ratio_ge {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hm : mass g ≠ 0) :
    64 * Real.exp (-2) / (Real.log x + 4) ^ 2 ≤ levyEnergy g / mass g := by
  have hmpos : 0 < mass g := (mass_nonneg g).lt_of_ne (Ne.symm hm)
  have hL : 0 < Real.log x := Real.log_pos hx
  set k : ℕ := ⌈Real.log x / 4⌉₊ with hkdef
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk1 : Real.log x / 4 ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.log x / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : Real.exp (-2) ≤ Real.exp (-(Real.log x / (2 * (k : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
    nlinarith [hk1]
  have hk2' : 16 * (k : ℝ) ^ 2 ≤ (Real.log x + 4) ^ 2 := by nlinarith [hk2, hkR, hL]
  have hstep : 64 * Real.exp (-2) / (Real.log x + 4) ^ 2
      ≤ 4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log x + 4) ^ 2), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
    calc 64 * Real.exp (-2) * (k : ℝ) ^ 2 = 4 * Real.exp (-2) * (16 * (k : ℝ) ^ 2) := by ring
      _ ≤ 4 * Real.exp (-2) * (Real.log x + 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hk2' (by positivity)
      _ ≤ 4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) * (Real.log x + 4) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
  have h0 := GroundEnergyFloor.levyTerm_zero_ge_shift hx hg hkpos
  have hS := RHClose.LevyFloor.summable_levyTerm hx hg
  have hle : levyTerm g 0 ≤ levyEnergy g := by
    unfold levyEnergy
    exact hS.le_tsum 0 fun i _ => levyTerm_nonneg x hx g hg i
  rw [le_div_iff₀ hmpos]
  have hmul := mul_le_mul_of_nonneg_right hstep hmpos.le
  have hform : 4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 * mass g
      = 4 * mass g * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2 := by ring
  rw [hform] at hmul
  linarith

/-- **The archimedean floor is at least `64e^{-2}/(log x + 4)²`** — order `(log x)^{-2}`. -/
theorem archFloor_ge {x : ℝ} (hx : 1 < x) :
    64 * Real.exp (-2) / (Real.log x + 4) ^ 2 ≤ archFloor x := by
  refine le_csInf (levyRayleighSet_nonempty hx) ?_
  rintro q ⟨g, hg, hm, rfl⟩
  exact levy_ratio_ge hx hg hm

/-! ## Part 2 — the matching upper bound: one bump, stretched to the window width -/

/-- The fixed profile: a `ContDiffBump` with radii `1/4, 1/2`, so `supp φ ⊆ [−1/2, 1/2]`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- **The trial family**: the profile stretched to the full window width `L = log x`. -/
def stretchAt (x : ℝ) : ℝ → ℝ := fun w => bump (w / Real.log x)

/-- The profile is itself a window at level `e` (`log e / 2 = 1/2 = rOut`). -/
theorem bump_isWindow : IsWindow (Real.exp 1) (⇑bump) := by
  refine ⟨bump.contDiff, bump.neg, ?_⟩
  intro w hw
  rw [Real.log_exp] at hw
  refine bump.zero_of_le_dist ?_
  show (1 : ℝ) / 2 ≤ dist w (0 : ℝ)
  rw [Real.dist_eq, sub_zero]
  linarith

theorem mass_bump_pos : 0 < mass (⇑bump) := by
  have hf0pos : 0 < bump 0 := bump.pos_of_mem_ball (by
    show (0 : ℝ) ∈ Metric.ball (0 : ℝ) bump.rOut
    rw [Metric.mem_ball, dist_self]
    show (0 : ℝ) < 1 / 2
    norm_num)
  have hcomp : HasCompactSupport (⇑bump) := bump.hasCompactSupport
  have heq : (fun w => (⇑bump : ℝ → ℝ) w ^ 2) = (⇑bump) * (⇑bump) := by
    funext w; rw [Pi.mul_apply, sq]
  have hcomp2 : HasCompactSupport (fun w => (⇑bump : ℝ → ℝ) w ^ 2) := by
    rw [heq]; exact hcomp.mul_right
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (bump.continuous.pow 2) hcomp2 (fun w => sq_nonneg _) (pow_ne_zero 2 hf0pos.ne')

theorem stretchAt_isWindow {x : ℝ} (hx : 1 < x) : IsWindow x (stretchAt x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => bump (w / Real.log x)) :=
      bump.contDiff.comp (contDiff_id.div_const _)
    exact hc
  · intro w
    show bump (-w / Real.log x) = bump (w / Real.log x)
    rw [neg_div]
    exact bump.neg _
  · intro w hw
    refine bump.zero_of_le_dist ?_
    show (1 : ℝ) / 2 ≤ dist (w / Real.log x) (0 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, le_div_iff₀ hL]
    linarith

/-- **Scaling law I**: `‖g_L‖² = L‖φ‖²`. -/
theorem mass_stretchAt {x : ℝ} (hx : 1 < x) :
    mass (stretchAt x) = Real.log x * mass (⇑bump) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  show (∫ w, (bump (w / Real.log x)) ^ 2) = Real.log x * ∫ v, (bump v) ^ 2
  have hfun : (fun w : ℝ => (bump (w / Real.log x)) ^ 2)
      = fun w : ℝ => (fun v : ℝ => (bump v) ^ 2) ((Real.log x)⁻¹ * w) := by
    funext w
    rw [div_eq_inv_mul]
  rw [hfun, MeasureTheory.Measure.integral_comp_mul_left (fun v : ℝ => (bump v) ^ 2)
    (Real.log x)⁻¹, inv_inv, abs_of_pos hL, smul_eq_mul]

/-- **Scaling law II**: `jump g_L u = L · jump φ (u/L)` — the exact statement that lets the
fixed profile's jump control the stretched window's Lévy integrand at every shift. -/
theorem jump_stretchAt {x : ℝ} (hx : 1 < x) (u : ℝ) :
    jump (stretchAt x) u = Real.log x * jump (⇑bump) (u / Real.log x) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  show (∫ w, (bump (w / Real.log x) - bump ((w + u) / Real.log x)) ^ 2)
      = Real.log x * ∫ v, (bump v - bump (v + u / Real.log x)) ^ 2
  have hfun : (fun w : ℝ => (bump (w / Real.log x) - bump ((w + u) / Real.log x)) ^ 2)
      = fun w : ℝ => (fun v : ℝ => (bump v - bump (v + u / Real.log x)) ^ 2)
          ((Real.log x)⁻¹ * w) := by
    funext w
    have h1 : (w + u) / Real.log x = (Real.log x)⁻¹ * w + u / Real.log x := by
      field_simp
    have h2 : w / Real.log x = (Real.log x)⁻¹ * w := div_eq_inv_mul w (Real.log x)
    rw [h1, h2]
  rw [hfun, MeasureTheory.Measure.integral_comp_mul_left
    (fun v : ℝ => (bump v - bump (v + u / Real.log x)) ^ 2) (Real.log x)⁻¹, inv_inv,
    abs_of_pos hL, smul_eq_mul]

/-- **The profile's jump is quadratic**: `jump φ s ≤ M s²` for one constant `M` and all `s ≥ 0`.
Lipschitz (bounded derivative, compact support) for `s ≤ 1`; the two-sided autocorrelation
ceiling `CombCeiling.abs_autocorr_le` for `s ≥ 1`. -/
theorem exists_bump_jump_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s → jump (⇑bump) s ≤ M * s ^ 2 := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (⇑bump) := bump.contDiff
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : ℝ, ‖deriv (⇑bump) y‖ ≤ C :=
    (HasCompactSupport.deriv bump.hasCompactSupport).exists_bound_of_continuous
      (hcd.continuous_deriv hone)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hdiff : Differentiable ℝ (⇑bump) := hcd.differentiable hne
  have hlip : ∀ a b : ℝ, |bump a - bump b| ≤ C * |a - b| := by
    intro a b
    have hLip : LipschitzWith C.toNNReal (⇑bump) := by
      refine lipschitzWith_of_nnnorm_deriv_le hdiff fun y => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC0]
      exact hC y
    have h := hLip.dist_le_mul a b
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC0] at h
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  -- the trivial ceiling, from the two-sided autocorrelation bound
  have htriv : ∀ s : ℝ, jump (⇑bump) s ≤ 4 * mass (⇑bump) := by
    intro s
    have hA := RHClose.CombCeiling.abs_autocorr_le (Real.exp 1) he1 (⇑bump) bump_isWindow s
    have hm : mass (⇑bump) = ∫ w, (bump w) ^ 2 := rfl
    rw [GroundEnergyFloor.jump_eq he1 bump_isWindow s, hm]
    have h := (abs_le.mp hA).1
    linarith
  -- the Lipschitz bound, valid for shifts below the profile width
  have hsmall : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → jump (⇑bump) s ≤ 4 * C ^ 2 * s ^ 2 := by
    intro s hs0 hs1
    have hzero : ∀ v : ℝ, v ∉ Set.Icc (-(1 + s)) (1 + s) → (bump v - bump (v + s)) ^ 2 = 0 := by
      intro v hv
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
      have hb1 : bump v = 0 := by
        refine bump.zero_of_le_dist ?_
        show (1 : ℝ) / 2 ≤ dist v (0 : ℝ)
        rw [Real.dist_eq, sub_zero]
        rcases hv with h | h
        · rw [abs_of_neg (by linarith : v < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < v)]; linarith
      have hb2 : bump (v + s) = 0 := by
        refine bump.zero_of_le_dist ?_
        show (1 : ℝ) / 2 ≤ dist (v + s) (0 : ℝ)
        rw [Real.dist_eq, sub_zero]
        rcases hv with h | h
        · rw [abs_of_neg (by linarith : v + s < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < v + s)]; linarith
      rw [hb1, hb2]; ring
    have hset : jump (⇑bump) s
        = ∫ v in Set.Icc (-(1 + s)) (1 + s), (bump v - bump (v + s)) ^ 2 :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    have hvol : (volume (Set.Icc (-(1 + s)) (1 + s))).toReal = 2 + 2 * s := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hbound : ‖∫ v in Set.Icc (-(1 + s)) (1 + s), (bump v - bump (v + s)) ^ 2‖
        ≤ (C * s) ^ 2 * (volume (Set.Icc (-(1 + s)) (1 + s))).toReal := by
      refine norm_setIntegral_le_of_norm_le_const ?_ ?_
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      · intro v _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hl := hlip v (v + s)
        have habs : |v - (v + s)| = s := by
          rw [show v - (v + s) = -s by ring, abs_neg, abs_of_nonneg hs0]
        rw [habs] at hl
        nlinarith [abs_nonneg (bump v - bump (v + s)), sq_abs (bump v - bump (v + s)),
          mul_nonneg hC0 hs0]
    rw [hvol] at hbound
    have hjnn : 0 ≤ jump (⇑bump) s := by
      unfold jump
      exact integral_nonneg fun v => sq_nonneg _
    rw [hset] at hjnn ⊢
    have habs2 : |∫ v in Set.Icc (-(1 + s)) (1 + s), (bump v - bump (v + s)) ^ 2|
        = ∫ v in Set.Icc (-(1 + s)) (1 + s), (bump v - bump (v + s)) ^ 2 := abs_of_nonneg hjnn
    rw [Real.norm_eq_abs, habs2] at hbound
    nlinarith [hbound, sq_nonneg (C * s), hs0, hs1, sq_nonneg C, sq_nonneg s]
  refine ⟨max (4 * C ^ 2) (4 * mass (⇑bump)), le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro s hs0
  have hmax0 : 0 ≤ max (4 * C ^ 2) (4 * mass (⇑bump)) :=
    le_trans (by positivity) (le_max_left _ _)
  rcases le_or_gt s 1 with hs1 | hs1
  · calc jump (⇑bump) s ≤ 4 * C ^ 2 * s ^ 2 := hsmall s hs0 hs1
      _ ≤ max (4 * C ^ 2) (4 * mass (⇑bump)) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hs2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    calc jump (⇑bump) s ≤ 4 * mass (⇑bump) := htriv s
      _ ≤ max (4 * C ^ 2) (4 * mass (⇑bump)) := le_max_right _ _
      _ ≤ max (4 * C ^ 2) (4 * mass (⇑bump)) * s ^ 2 := by nlinarith

/-- `Γ(3) = ∫₀^∞ t² e^{−t} dt` — carried as a finite constant; its value is never used. -/
def expMoment : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t)

theorem integrableOn_sq_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u => u ^ 2 * Real.exp (-b * u)) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := b)
    (by norm_num) le_rfl hb
  refine h.congr_fun ?_ measurableSet_Ioi
  intro u hu
  have hu0 : (0 : ℝ) < u := hu
  have h1 : u ^ (1 : ℝ) = u := Real.rpow_one u
  have h2 : u ^ (2 : ℝ) = u ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [h1, h2]

/-- The scaled second moment: `∫₀^∞ u² e^{−bu} du = Γ(3)/b³`. -/
theorem integral_sq_exp {b : ℝ} (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u)) = expMoment / b ^ 3 := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ 2 * Real.exp (-t)) 0 hb
  rw [mul_zero] at h
  have hL : (∫ x in Set.Ioi (0 : ℝ), (b * x) ^ 2 * Real.exp (-(b * x)))
      = b ^ 2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [show -(b * u) = -b * u by ring]
    ring
  rw [hL, smul_eq_mul] at h
  have hb3 : (0 : ℝ) < b ^ 3 := by positivity
  have hb2 : (b : ℝ) ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hb3.ne']
  have hexp : expMoment = ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-x) := rfl
  rw [hexp]
  field_simp at h ⊢
  nlinarith [h, sq_nonneg b]

theorem expMoment_nonneg : 0 ≤ expMoment := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  positivity

/-- **Every Lévy term of the stretched window is `O(1/L)`.** -/
theorem levyTerm_stretchAt_le {x : ℝ} (hx : 1 < x) {M : ℝ} (_hM : 0 ≤ M)
    (hjump : ∀ s : ℝ, 0 ≤ s → jump (⇑bump) s ≤ M * s ^ 2) (n : ℕ) :
    levyTerm (stretchAt x) n
      ≤ M * expMoment / (Real.log x * (2 * (n : ℝ) + 1 / 2) ^ 3) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hw := stretchAt_isWindow hx
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hb
  have hbpos : 0 < b := by rw [hb]; positivity
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)
          * ((∫ w, stretchAt x w ^ 2) - autocorr (stretchAt x) u)
        ≤ M / Real.log x * (u ^ 2 * Real.exp (-b * u)) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hjeq := GroundEnergyFloor.jump_eq hx hw u
    have hscale := jump_stretchAt hx u
    have hbnd := hjump (u / Real.log x) (by positivity)
    have hmass : mass (stretchAt x) = ∫ w, stretchAt x w ^ 2 := rfl
    have hkey : (∫ w, stretchAt x w ^ 2) - autocorr (stretchAt x) u
        ≤ M * u ^ 2 / (2 * Real.log x) := by
      rw [← hmass]
      have h1 : jump (stretchAt x) u ≤ Real.log x * (M * (u / Real.log x) ^ 2) := by
        rw [hscale]
        exact mul_le_mul_of_nonneg_left hbnd hL.le
      have h2 : Real.log x * (M * (u / Real.log x) ^ 2) = M * u ^ 2 / Real.log x := by
        field_simp
      rw [h2] at h1
      have hdiv : M * u ^ 2 / (2 * Real.log x) = M * u ^ 2 / Real.log x / 2 := by
        rw [div_div, mul_comm (Real.log x) 2]
      rw [hdiv]
      linarith [hjeq, h1]
    have hexp : (-(2 * (n : ℝ) + 1 / 2) * u) = -b * u := by rw [hb]
    rw [hexp]
    have hfin := mul_le_mul_of_nonneg_left hkey
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-b * u))
    calc 2 * Real.exp (-b * u) * ((∫ w, stretchAt x w ^ 2) - autocorr (stretchAt x) u)
        ≤ 2 * Real.exp (-b * u) * (M * u ^ 2 / (2 * Real.log x)) := hfin
      _ = M / Real.log x * (u ^ 2 * Real.exp (-b * u)) := by field_simp
  have hint1 := RHClose.LevyFloor.integrable_levy_integrand hx hw n
  have hint2 : IntegrableOn (fun u => M / Real.log x * (u ^ 2 * Real.exp (-b * u)))
      (Set.Ioi (0 : ℝ)) := (integrableOn_sq_exp hbpos).const_mul _
  have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpt
  rw [MeasureTheory.integral_const_mul, integral_sq_exp hbpos] at hmono
  have hlev : levyTerm (stretchAt x) n = ∫ u in Set.Ioi (0 : ℝ),
      2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u)
        * ((∫ w, stretchAt x w ^ 2) - autocorr (stretchAt x) u) := rfl
  rw [hlev]
  refine le_trans hmono (le_of_eq ?_)
  field_simp

theorem summable_inv_cube : Summable (fun n : ℕ => 1 / (2 * (n : ℝ) + 1 / 2) ^ 3) := by
  have hbase : Summable (fun n : ℕ => 8 * (1 / ((n : ℝ) + 1) ^ 3)) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
      (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    exact h2.mul_left 8
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrw : (8 : ℝ) * (1 / ((n : ℝ) + 1) ^ 3) = 8 / ((n : ℝ) + 1) ^ 3 := by ring
  rw [hrw, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg hn 3, sq_nonneg ((n : ℝ)), hn]

/-- `Σ_n (2n+½)^{-3} = ζ(3,¼)/8 = 8.08298374…`; carried as a finite constant, value never
used (only its finiteness, `summable_inv_cube`). -/
def cubeSum : ℝ := ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1 / 2) ^ 3

theorem cubeSum_nonneg : 0 ≤ cubeSum :=
  tsum_nonneg fun n => by positivity

/-- **The whole archimedean energy of the stretched window is `O(1/L)`**, against mass `~L`. -/
theorem levyEnergy_stretchAt_le {x : ℝ} (hx : 1 < x) {M : ℝ} (hM : 0 ≤ M)
    (hjump : ∀ s : ℝ, 0 ≤ s → jump (⇑bump) s ≤ M * s ^ 2) :
    levyEnergy (stretchAt x) ≤ M * expMoment * cubeSum / Real.log x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hw := stretchAt_isWindow hx
  have hS := RHClose.LevyFloor.summable_levyTerm hx hw
  have hmaj : Summable
      (fun n : ℕ => M * expMoment / Real.log x * (1 / (2 * (n : ℝ) + 1 / 2) ^ 3)) :=
    summable_inv_cube.mul_left _
  have hle : ∀ n : ℕ, levyTerm (stretchAt x) n
      ≤ M * expMoment / Real.log x * (1 / (2 * (n : ℝ) + 1 / 2) ^ 3) := by
    intro n
    have h := levyTerm_stretchAt_le hx hM hjump n
    refine le_trans h (le_of_eq ?_)
    have hbp : (0 : ℝ) < 2 * (n : ℝ) + 1 / 2 := by positivity
    field_simp
  have hcomp : (∑' n : ℕ, levyTerm (stretchAt x) n)
      ≤ ∑' n : ℕ, M * expMoment / Real.log x * (1 / (2 * (n : ℝ) + 1 / 2) ^ 3) :=
    Summable.tsum_le_tsum hle hS hmaj
  rw [tsum_mul_left] at hcomp
  have hcube : (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1 / 2) ^ 3) = cubeSum := rfl
  rw [hcube] at hcomp
  have hid : M * expMoment / Real.log x * cubeSum = M * expMoment * cubeSum / Real.log x := by
    field_simp
  unfold levyEnergy
  rw [hid] at hcomp
  exact hcomp

/-- **THE UPPER BOUND.** A finite constant `C` with `archFloor x ≤ C/(log x)²` at every width. -/
theorem exists_archFloor_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 < x → archFloor x ≤ C / (Real.log x) ^ 2 := by
  obtain ⟨M, hM0, hjump⟩ := exists_bump_jump_bound
  have hmb := mass_bump_pos
  have hexp := expMoment_nonneg
  have hcs := cubeSum_nonneg
  refine ⟨M * expMoment * cubeSum / mass (⇑bump), by positivity, ?_⟩
  intro x hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hw := stretchAt_isWindow hx
  have hmass : mass (stretchAt x) = Real.log x * mass (⇑bump) := mass_stretchAt hx
  have hmpos : 0 < mass (stretchAt x) := by rw [hmass]; exact mul_pos hL hmb
  have hinf : archFloor x ≤ levyEnergy (stretchAt x) / mass (stretchAt x) :=
    csInf_le (levyRayleighSet_bddBelow hx) ⟨stretchAt x, hw, hmpos.ne', rfl⟩
  have hnum := levyEnergy_stretchAt_le hx hM0 hjump
  have hratio : levyEnergy (stretchAt x) / mass (stretchAt x)
      ≤ M * expMoment * cubeSum / mass (⇑bump) / (Real.log x) ^ 2 := by
    rw [div_le_div_iff₀ hmpos (by positivity), hmass]
    have hid : M * expMoment * cubeSum / mass (⇑bump) * (Real.log x * mass (⇑bump))
        = M * expMoment * cubeSum * Real.log x := by field_simp
    rw [hid]
    have hstep := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (Real.log x) ^ 2)
    have hid2 : M * expMoment * cubeSum / Real.log x * (Real.log x) ^ 2
        = M * expMoment * cubeSum * Real.log x := by field_simp
    rw [hid2] at hstep
    exact hstep
  linarith

/-! ## Part 3 — the consequence: no constant floor, and the digamma constant is out of reach -/

/-- **`k(0) < −4`, DISCHARGED.** `archKernel_zero_closed` plus Mathlib's
`one_half_lt_eulerMascheroniConstant`, `pi_gt_d2`, `log_two_gt_d9`, `log_pos`. This retires the
named hypothesis of `GroundEnergyFloor.logSquareFloor_neg` and
`CombTelescope.fullRecoveryFloor_neg`. -/
theorem archKernel_zero_lt_neg_four : RiemannHypothesis.archKernel 0 < -4 := by
  rw [RiemannHypothesis.archKernel_zero_closed]
  have hγ : (1 : ℝ) / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hπ : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith)
  linarith

/-- **The floor decays below every positive level.** -/
theorem archFloor_lt_of_large {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x → archFloor x < ε := by
  obtain ⟨C, hC0, hC⟩ := exists_archFloor_le
  have hs : 0 ≤ Real.sqrt (C / ε) := Real.sqrt_nonneg _
  have hX1 : (1 : ℝ) < Real.exp (Real.sqrt (C / ε) + 1) := by
    have := Real.add_one_le_exp (Real.sqrt (C / ε) + 1)
    linarith
  refine ⟨Real.exp (Real.sqrt (C / ε) + 1), hX1, ?_⟩
  intro x hxX
  have hx1 : 1 < x := lt_of_lt_of_le hX1 hxX
  have hlogx : Real.sqrt (C / ε) + 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hxX
    rwa [Real.log_exp] at h
  have hL : 0 < Real.log x := by linarith
  have hsqrt : Real.sqrt (C / ε) ^ 2 = C / ε := Real.sq_sqrt (by positivity)
  have hsq : C / ε < (Real.log x) ^ 2 := by nlinarith [hlogx, hs, hsqrt]
  have hfin : C / (Real.log x) ^ 2 < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hsq
    linarith
  linarith [hC x hx1]

/-- **THE NEGATIVE, stated plainly**: no constant archimedean floor exists. -/
theorem no_constant_archFloor :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 < x → c ≤ archFloor x := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨X, hX1, hX⟩ := archFloor_lt_of_large hc
  have h1 : archFloor (max X 2) < c := hX _ (le_max_left _ _)
  have h2 : c ≤ archFloor (max X 2) :=
    hall _ (lt_of_lt_of_le one_lt_two (le_max_right _ _))
  linarith

/-- **Beyond an explicit width the archimedean side cannot pay the digamma constant**: the
hypothesis `V + k(0) ≤ 0` of `LevyFloor.comb_discarding_cap` holds at `V = archFloor x`. -/
theorem exists_width_arch_deficit :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x → archFloor x + RiemannHypothesis.archKernel 0 < 0 := by
  have hk := archKernel_zero_lt_neg_four
  obtain ⟨X, hX1, hX⟩ :=
    archFloor_lt_of_large (show (0 : ℝ) < -RiemannHypothesis.archKernel 0 by linarith)
  exact ⟨X, hX1, fun x hx => by linarith [hX x hx]⟩

/-- **The route is finished.** At the TRUE archimedean floor — not an estimate of it — the
comb-discarding cap bites unconditionally: `archFloor x − κ(x) < 0` for all large `x`. With
`CombTelescope.fullRecoveryFloor_neg` (full comb recovery still leaves `A_k + k(0) < 0`) the
ground-state floor family cannot reach `0` from either side. -/
theorem full_recovery_fails_at_true_floor :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x → archFloor x - GroundState.kappa x < 0 := by
  obtain ⟨X, hX1, hX⟩ := exists_width_arch_deficit
  refine ⟨max X 2, lt_of_lt_of_le hX1 (le_max_left _ _), ?_⟩
  intro x hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  exact RHClose.LevyFloor.comb_discarding_cap_neg (le_of_lt (hX x hxX))
    (GroundEnergyFloor.combMass_pos hx2)

end

#print axioms RHClose.ArchFloor.levyRayleighSet
#print axioms RHClose.ArchFloor.archFloor
#print axioms RHClose.ArchFloor.levyRayleighSet_nonempty
#print axioms RHClose.ArchFloor.levyRayleighSet_bddBelow
#print axioms RHClose.ArchFloor.archFloor_nonneg
#print axioms RHClose.ArchFloor.levy_ratio_ge
#print axioms RHClose.ArchFloor.archFloor_ge
#print axioms RHClose.ArchFloor.bump
#print axioms RHClose.ArchFloor.stretchAt
#print axioms RHClose.ArchFloor.bump_isWindow
#print axioms RHClose.ArchFloor.mass_bump_pos
#print axioms RHClose.ArchFloor.stretchAt_isWindow
#print axioms RHClose.ArchFloor.mass_stretchAt
#print axioms RHClose.ArchFloor.jump_stretchAt
#print axioms RHClose.ArchFloor.exists_bump_jump_bound
#print axioms RHClose.ArchFloor.expMoment
#print axioms RHClose.ArchFloor.integrableOn_sq_exp
#print axioms RHClose.ArchFloor.integral_sq_exp
#print axioms RHClose.ArchFloor.expMoment_nonneg
#print axioms RHClose.ArchFloor.levyTerm_stretchAt_le
#print axioms RHClose.ArchFloor.summable_inv_cube
#print axioms RHClose.ArchFloor.cubeSum
#print axioms RHClose.ArchFloor.cubeSum_nonneg
#print axioms RHClose.ArchFloor.levyEnergy_stretchAt_le
#print axioms RHClose.ArchFloor.exists_archFloor_le
#print axioms RHClose.ArchFloor.archKernel_zero_lt_neg_four
#print axioms RHClose.ArchFloor.archFloor_lt_of_large
#print axioms RHClose.ArchFloor.no_constant_archFloor
#print axioms RHClose.ArchFloor.exists_width_arch_deficit
#print axioms RHClose.ArchFloor.full_recovery_fails_at_true_floor

end RHClose.ArchFloor
