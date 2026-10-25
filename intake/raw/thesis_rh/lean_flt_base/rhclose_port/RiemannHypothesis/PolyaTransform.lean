/-
# PolyaTransform — the Pólya-kernel Mellin transform identity, unconditionally

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "mellin\|Mellin" RiemannHypothesis --include='*.lean'`
— confirms the only prior Mellin content is the one-sided `completedRiemannZeta₀ w =
mellin P.f_modif (w/2)/2` route in `XiConj.lean`/`Xi.lean` (not this file's two-sided
`mellinWindow`), and `PolyaKernel.lean`/`PolyaKernelSchwartz.lean`'s own already-recorded
absence of a Pólya/de Bruijn kernel transform anywhere in the tree — genuine absence,
confirmed again here; this file supplies exactly that missing identity.

**The Mathlib reductions this file stands on** (grep across `.lake/packages/mathlib`, terms
shown: `integral_cpow_mul_exp_neg_mul_Ioi`, `mellin_differentiableAt_of_isBigO_rpow_exp`,
`GammaIntegral_convergent`, `integral_tsum_of_summable_integral_norm`,
`eqOn_of_preconnected_of_eventuallyEq`):
* `Complex.integral_cpow_mul_exp_neg_mul_Ioi` (`Mathlib/Analysis/SpecialFunctions/Gamma/
  Basic.lean:373`) — the COMPLEX two-sided Gamma integral `∫ t in Ioi 0, t^(a-1)*exp(-(r*t))
  = (1/r)^a*Γ(a)` for complex `a` with `0 < a.re`, real `r > 0` — the complex generalization
  of `PolyaKernel.polya_gamma_integral`'s real Gamma-integral engine, composed (exactly as
  that proof does) with `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`
  (`Mathlib/MeasureTheory/Function/JacobianOneDim.lean:66`, unconditional, any Banach
  codomain) for the SAME `w ↦ exp(2w)` substitution, reproved standalone below (`polya_exp2_image`,
  `polya_exp2_injOn` of `PolyaKernel.lean` are `private` there, not importable, so redeclared
  privately here — same technique, not a new derivation).
* `Complex.GammaIntegral_convergent` (`Gamma/Basic.lean:89`) + `integrableOn_Ioi_comp_mul_left_iff`
  (`Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean:1139`) — the integrability side of
  the classical Gamma integral, scaled, EXACTLY the pattern
  `Mathlib/NumberTheory/LSeries/MellinEqDirichlet.lean:43-50`'s `hasSum_mellin` uses to
  discharge its own integrability branch; reused here for the per-term integrability of
  `mellinWindow`'s Fubini swap.
* `MeasureTheory.integral_tsum_of_summable_integral_norm`
  (`Mathlib/MeasureTheory/Integral/DominatedConvergence.lean:156`) — the tsum/integral Fubini
  swap, phrased via real summability of `∫‖term‖`, exactly the mandate's item 1 majorant
  route (majorant values supplied by `PolyaKernel.polya_gamma_integral`, the REAL Gamma
  integral, already public).
* `Mathlib.NumberTheory.LSeries.RiemannZeta.zeta_eq_tsum_one_div_nat_cpow`,
  `completedZeta_eq_tsum_of_one_lt_re` (`RiemannZeta.lean:167,182`) — already used by
  `Xi.lean`'s own growth-bound layer — for the Dirichlet-series/completed-zeta bridge;
  `Complex.Gamma_add_one` (`Gamma/Basic.lean:313`) for the Γ(z+2) = (z+1)zΓ(z) collapse
  fixing `c = 1/2` (module docstring of `PolyaKernel.lean`).
* `Mathlib.Analysis.MellinTransform.mellin_differentiableAt_of_isBigO_rpow_exp`
  (`MellinTransform.lean:425`) — Mathlib's own Mellin-transform holomorphy-from-exponential-
  decay theorem, applied (after the SAME `w ↦ exp(2w)` substitution recast as Mathlib's
  one-sided `mellin`) to Φ's own super-exponential decay
  (`PolyaKernelSchwartz.polya_decay_two_sided`) — this is the route that "gives the
  analyticity for free" the mandate asks to look for; used, not rebuilt.
* `AnalyticOnNhd.eq_of_eventuallyEq` (`Mathlib/Analysis/Analytic/Uniqueness.lean:236`, via
  `PreconnectedSpace ℂ`) — the identity theorem, applied with `eventuallyEq` on the OPEN set
  `{ρ | 1 < ρ.re}` (a neighborhood of any of its points, e.g. `ρ₀ = 2`), simpler than the
  `frequently_eq` route the mandate anticipated (not needed: the region of agreement is open,
  not just a discrete ray).

This file stands on `RiemannHypothesis/PolyaKernelSchwartz.lean` (whole, read; imports
`PolyaKernel.lean`, `ZeroSideForm.lean`, `KappaNoncollapsing.lean` transitively) for `Phi`,
`PolyaTransform`, `polyaSmoothEven_holds`, `polyaMellinIntegrable_holds`,
`polya_decay_two_sided`, `polya_cutIdentity_of_transform`, `groundEnergy_le_tail_of_transform`;
`RiemannHypothesis/Xi.lean` for `Xi.xi`, `Xi.xi_differentiable`, `Xi.xi_eq_completed`;
`RiemannHypothesis/ExplicitFormulaWindows.lean` for `mellinWindow` (line 348); `PolyaKernel.lean`
for `polya_gamma_integral` (the real Gamma integral, reused for the majorant bound) and
`polya_isNullOnZeros_of_transform`.

## What is proved

`polyaTransform_holds : PolyaTransform`, i.e. `∀ ρ : ℂ, mellinWindow Phi ρ = (1/2:ℂ) * xi ρ`,
UNCONDITIONALLY — closing the residual `PolyaKernel.lean`/`PolyaKernelSchwartz.lean` both
carried as a named hypothesis. Consequences instantiated unconditionally:
`polya_isNullOnZeros`, `polya_cutIdentity`, `groundEnergy_le_tail`.

## Tier

Theorem-grade: every declaration is pure trio (`propext, Classical.choice, Quot.sound`), no
`sorry`, no new `axiom`.
-/
import RiemannHypothesis.PolyaKernelSchwartz
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

set_option maxHeartbeats 4000000

namespace RiemannHypothesis.PolyaKernel

open MeasureTheory RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.Xi RiemannHypothesis.KappaNoncollapsing
open Complex

/-! ## §1. The `w ↦ exp(2w)` substitution facts (redeclared privately — `PolyaKernel.lean`'s
own copies are `private` there, hence not importable). -/

private theorem polyaT_exp2_image : (fun w : ℝ => Real.exp (2 * w)) '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext t
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  constructor
  · rintro ⟨w, rfl⟩; positivity
  · intro ht
    exact ⟨Real.log t / 2, by
      show Real.exp (2 * (Real.log t / 2)) = t
      rw [show (2 : ℝ) * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht]⟩

private theorem polyaT_exp2_injOn : Set.InjOn (fun w : ℝ => Real.exp (2 * w)) Set.univ := by
  intro w1 _ w2 _ h
  simp only at h
  have h2 : (2 : ℝ) * w1 = 2 * w2 := Real.exp_injective h
  linarith

private theorem polyaT_hderiv : ∀ w ∈ (Set.univ : Set ℝ),
    HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w)) (Real.exp (2 * w) * 2) Set.univ w :=
  fun w _ => ((hasDerivAt_const_mul (2 : ℝ) (x := w)).exp).hasDerivWithinAt

/-! ## §2. The complex two-sided Gamma integral — the complex analogue of
`PolyaKernel.polya_gamma_integral`, standing on `Complex.integral_cpow_mul_exp_neg_mul_Ioi`. -/

/-- **The complex two-sided Gamma integral**: `∫ w, e^{aw}·e^{-c·e^{2w}} dw = (1/2)·c^{-a/2}·Γ(a/2)`,
for real `c > 0` and complex `a` with `0 < Re a`. The complex analogue of
`PolyaKernel.polya_gamma_integral`, same change-of-variables engine. -/
theorem polya_gamma_integral_complex (c : ℝ) (a : ℂ) (hc : 0 < c) (ha : 0 < a.re) :
    ∫ w : ℝ, Complex.exp (a * (w : ℂ)) * (Real.exp (-(c * Real.exp (2 * w))) : ℂ)
      = (1 / 2 : ℂ) * (c : ℂ) ^ (-(a / 2)) * Complex.Gamma (a / 2) := by
  have ha2 : (0 : ℝ) < (a / 2).re := by
    have : (a / 2).re = a.re / 2 := by simp
    rw [this]; linarith
  have hkey := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ polyaT_hderiv polyaT_exp2_injOn
      (fun t : ℝ => (t : ℂ) ^ (a / 2 - 1) * Complex.exp (-((c : ℂ) * t)))
  rw [polyaT_exp2_image] at hkey
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi ha2 hc] at hkey
  have hrhs : (∫ w : ℝ in Set.univ, |Real.exp (2 * w) * 2| •
        ((fun t : ℝ => (t : ℂ) ^ (a / 2 - 1) * Complex.exp (-((c : ℂ) * t))) (Real.exp (2 * w))))
      = 2 * ∫ w : ℝ, Complex.exp (a * (w : ℂ)) * (Real.exp (-(c * Real.exp (2 * w))) : ℂ) := by
    rw [MeasureTheory.setIntegral_univ]
    rw [show (∫ w : ℝ, |Real.exp (2 * w) * 2| •
          ((fun t : ℝ => (t : ℂ) ^ (a / 2 - 1) * Complex.exp (-((c : ℂ) * t))) (Real.exp (2 * w))))
        = ∫ w : ℝ, 2 * (Complex.exp (a * (w:ℂ)) * (Real.exp (-(c * Real.exp (2 * w))) : ℂ)) from ?_,
      MeasureTheory.integral_const_mul]
    congr 1
    funext w
    have hpow : (Real.exp (2 * w) : ℂ) ^ (a / 2 - 1) = Complex.exp ((a - 2) * (w:ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        show Complex.log (Real.exp (2*w) : ℂ) = ((2*w : ℝ) : ℂ) from by
          rw [← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]]
      congr 1
      push_cast
      ring
    dsimp only
    rw [Complex.real_smul, hpow, abs_of_pos (by positivity : (0:ℝ) < Real.exp (2 * w) * 2)]
    have hexp : Complex.exp (2 * (w:ℂ)) * Complex.exp ((a - 2) * (w:ℂ)) = Complex.exp (a * (w:ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hcast2 : ((Real.exp (2 * w) * 2 : ℝ) : ℂ) = Complex.exp (2 * (w:ℂ)) * 2 := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      have h1 : ((2 * w : ℝ) : ℂ) = 2 * (w:ℂ) := by push_cast; ring
      rw [h1]
      norm_num
    have hcastexp : (Real.exp (-(c * Real.exp (2 * w))) : ℂ)
        = Complex.exp (-((c:ℂ) * (Real.exp (2*w) : ℂ))) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hcast2, hcastexp]
    calc Complex.exp (2 * (w:ℂ)) * 2 *
          (Complex.exp ((a - 2) * (w:ℂ)) * Complex.exp (-((c:ℂ) * (Real.exp (2*w) : ℂ))))
        = 2 * (Complex.exp (2 * (w:ℂ)) * Complex.exp ((a - 2) * (w:ℂ))) *
            Complex.exp (-((c:ℂ) * (Real.exp (2*w) : ℂ))) := by ring
      _ = 2 * Complex.exp (a * (w:ℂ)) * Complex.exp (-((c:ℂ) * (Real.exp (2*w) : ℂ))) := by
          rw [hexp]
      _ = 2 * (Complex.exp (a * (w:ℂ)) * Complex.exp (-((c:ℂ) * (Real.exp (2*w) : ℂ)))) := by ring
  rw [hrhs] at hkey
  have hc_rpow : ((1:ℂ) / (c:ℂ)) ^ (a / 2) = (c:ℂ) ^ (-(a / 2)) := by
    rw [one_div, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg hc.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg]
  rw [hc_rpow] at hkey
  linear_combination (-1/2 : ℂ) * hkey

/-! ## §3. The unconditional substitution identity `mellinWindow Φ ρ = (1/2)·mellin PhiLog s(ρ)`

Standing on `MeasureTheory.integral_image_eq_integral_abs_deriv_smul` again (the SAME
`w ↦ exp(2w)` substitution §2 uses), applied ONCE to the whole `Phi`, not per Gamma-integral
term — this identity does not depend on Φ's internal series structure at all, and is
UNCONDITIONAL (holds for every `ρ : ℂ`, no `Re ρ > 1` hypothesis). -/

/-- A general cpow-of-positive-real-base identity: `(x:ℂ)^z = exp(z·log x)` for `x > 0`,
`z : ℂ` — the complex-exponent generalization of `Real.rpow_def_of_pos`. -/
private theorem polyaT_cpow_real_pos (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp (z * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

/-- Φ recast as a function of the Mellin variable `t = e^{2w}` — Mathlib's ONE-SIDED `mellin`
sees Φ through this. -/
noncomputable def PhiLog (t : ℝ) : ℂ := (Phi (Real.log t / 2) : ℂ)

/-- **The substitution identity**, unconditional (for EVERY `ρ : ℂ`): `mellinWindow Φ ρ =
(1/2)·mellin PhiLog ((ρ-1/2)/2)`. -/
theorem mellinWindow_eq_mellin (ρ : ℂ) :
    mellinWindow Phi ρ = (1 / 2 : ℂ) * mellin PhiLog ((ρ - 1 / 2) / 2) := by
  set s : ℂ := (ρ - 1 / 2) / 2 with hsdef
  set g : ℝ → ℂ := fun t => (1 / 2 : ℂ) * (t : ℂ) ^ (s - 1) * PhiLog t with hgdef
  have hkey := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ polyaT_hderiv polyaT_exp2_injOn g
  rw [polyaT_exp2_image] at hkey
  have hLHS : (∫ t : ℝ in Set.Ioi 0, g t) = (1 / 2 : ℂ) * mellin PhiLog s := by
    unfold mellin
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext t
    rw [hgdef]
    simp only [smul_eq_mul]
    ring
  have hRHS : (∫ w : ℝ in Set.univ, |Real.exp (2 * w) * 2| • g (Real.exp (2 * w)))
      = mellinWindow Phi ρ := by
    rw [MeasureTheory.setIntegral_univ]
    unfold mellinWindow
    congr 1
    funext w
    have hlog : Real.log (Real.exp (2 * w)) / 2 = w := by rw [Real.log_exp]; ring
    have hphilog : PhiLog (Real.exp (2 * w)) = (Phi w : ℂ) := by
      unfold PhiLog; rw [hlog]
    have hcpow : (Real.exp (2 * w) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * (2 * w : ℂ)) := by
      rw [polyaT_cpow_real_pos _ (Real.exp_pos _), Real.log_exp]
      congr 1
      push_cast
      ring
    have hexpcast : (Real.exp (2 * w) : ℂ) = Complex.exp (2 * (w:ℂ)) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hcombine : Complex.exp (2 * (w:ℂ)) * Complex.exp ((s - 1) * (2 * w : ℂ))
        = Complex.exp ((ρ - 1 / 2) * (w:ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hsdef]
      ring
    rw [hgdef]
    dsimp only
    rw [Complex.real_smul, abs_of_pos (by positivity : (0:ℝ) < Real.exp (2 * w) * 2),
      hphilog, hcpow]
    calc ((Real.exp (2 * w) * 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ))
        = (((Real.exp (2 * w) : ℝ) : ℂ) * 2 * (1 / 2 : ℂ)) *
            Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ) := by push_cast; ring
      _ = (Real.exp (2 * w) : ℂ) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ) := by ring
      _ = Complex.exp (2 * (w:ℂ)) * Complex.exp ((s - 1) * (2 * w : ℂ)) * (Phi w : ℂ) := by
          rw [hexpcast]
      _ = Complex.exp ((ρ - 1 / 2) * (w:ℂ)) * (Phi w : ℂ) := by rw [hcombine]
      _ = (Phi w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w:ℂ)) := by ring
  rw [hLHS, hRHS] at hkey
  exact hkey.symm

/-! ## §4. The Dirichlet-series value of `mellin PhiLog s`, `Re ρ > 1`

Standing on `Mathlib.NumberTheory.LSeries.MellinEqDirichlet.hasSum_mellin_pi_mul` — Mathlib's
own "Mellin transform of a power series in `exp(-πqt)` is a Dirichlet series" engine — applied
separately to the two pure theta-type pieces `polyaA`, `polyaB` that `PhiLog` decomposes into
(the `t^{9/4}`, `t^{5/4}` prefactors are absorbed via `mellin_cpow_smul`, unconditional). -/

private theorem polyaT_summable_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) := by
  have hπt : 0 < Real.pi * t := by positivity
  have hk : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(Real.pi * t) * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul k hπt
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hk
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hstep : Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) ≤ Real.exp (-(Real.pi * t) * n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnn) ht.le, Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

/-- `A(t) := Σ_{n≥0} n⁴·e^{-πn²t}` — the `n⁴`-weighted theta series (`n=0` term is `0`). -/
noncomputable def polyaA (t : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ 4 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)

/-- `B(t) := Σ_{n≥0} n²·e^{-πn²t}` — the `n²`-weighted theta series (`n=0` term is `0`). -/
noncomputable def polyaB (t : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)

private theorem hasSum_polyaA {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n : ℂ) ^ 4 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
      ((polyaA t : ℝ) : ℂ) := by
  have hreal : HasSum (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (polyaA t) :=
    (polyaT_summable_pow 4 ht).hasSum
  have hmap := hreal.mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply] at hmap
  convert hmap using 2 with n
  push_cast
  ring

private theorem hasSum_polyaB {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n : ℂ) ^ 2 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
      ((polyaB t : ℝ) : ℂ) := by
  have hreal : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)) (polyaB t) :=
    (polyaT_summable_pow 2 ht).hasSum
  have hmap := hreal.mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply] at hmap
  convert hmap using 2 with n
  push_cast
  ring

/-- The termwise match between the Gamma-integral series and the Dirichlet series `n^{-ρ}`:
`(n:ℂ)^k / ((n:ℝ)^2 : ℝ)^((ρ+k)/2) = 1/(n:ℂ)^ρ` (the `r_i^2` in the theta exponent is ALWAYS
the square; only the front weight `k` varies between `A`, `B`, so only the Mellin SHIFT
`(ρ+k)/2` varies). -/
private theorem polyaT_zeta_term_eq (n : ℕ) (hn : 0 < n) (k : ℕ) (ρ : ℂ) :
    (n : ℂ) ^ k / (((n : ℝ) ^ 2 : ℝ) : ℂ) ^ ((ρ + k) / 2) = 1 / (n : ℂ) ^ ρ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnsqR : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [polyaT_cpow_real_pos _ hnsqR ((ρ + k) / 2), Real.log_pow]
  have hnk : (n : ℂ) ^ k = Complex.exp ((k:ℂ) * (Real.log (n:ℝ) : ℂ)) := by
    rw [show ((k:ℂ)) = ((k:ℕ):ℂ) from rfl, ← Complex.cpow_natCast (n:ℂ) k,
      show ((n:ℂ)) = ((n:ℝ):ℂ) from by push_cast; ring, polyaT_cpow_real_pos _ hnR (k:ℂ)]
  have hnrho : (n : ℂ) ^ ρ = Complex.exp (ρ * (Real.log (n:ℝ) : ℂ)) :=
    polyaT_cpow_real_pos _ hnR ρ
  rw [hnk, hnrho, eq_div_iff (Complex.exp_ne_zero _), div_mul_eq_mul_div, ← Complex.exp_add,
    ← Complex.exp_sub, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- **`A`'s Mellin transform**: `mellin (A:ℝ→ℂ) ((ρ+4)/2) = π^{-(ρ+4)/2}·Γ((ρ+4)/2)·ζ(ρ)`, for
`1 < ρ.re`. -/
theorem mellin_polyaA_eq (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin (fun t => (polyaA t : ℂ)) ((ρ + 4) / 2)
      = (Real.pi : ℂ) ^ (-((ρ + 4) / 2)) * Complex.Gamma ((ρ + 4) / 2) * riemannZeta ρ := by
  have hs : (0 : ℝ) < ((ρ + 4) / 2).re := by
    have h : ((ρ + 4) / 2).re = (ρ.re + 4) / 2 := by simp
    rw [h]; linarith
  have hq : ∀ n : ℕ, (n : ℂ) ^ 4 = 0 ∨ 0 < (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · left; simp
    · right; positivity
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (n : ℂ) ^ 4 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
        ((polyaA t : ℝ) : ℂ) := fun t ht => hasSum_polyaA ht
  have h_sum : Summable (fun n : ℕ => ‖(n : ℂ) ^ 4‖ / ((n : ℝ) ^ 2) ^ ((ρ + 4) / 2).re) := by
    have heq : ((ρ + 4) / 2).re = (ρ.re + 4) / 2 := by simp
    rw [heq]
    have hexp : ∀ n : ℕ, ‖(n : ℂ) ^ 4‖ / ((n : ℝ) ^ 2) ^ ((ρ.re + 4) / 2) = (n : ℝ) ^ (-ρ.re) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
        rw [Real.zero_rpow (by linarith : -ρ.re ≠ 0)]
      · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : ‖(n:ℂ)^4‖ = (n:ℝ)^4 := by rw [norm_pow, Complex.norm_natCast]
        rw [h1, ← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_mul hnpos.le, ← Real.rpow_natCast (n:ℝ) 4,
          ← Real.rpow_sub hnpos]
        congr 1
        ring
    simp_rw [hexp]
    apply Real.summable_nat_rpow.mpr
    linarith
  have hmain := hasSum_mellin_pi_mul hq hs hF h_sum
  rw [← hmain.tsum_eq, zeta_eq_tsum_one_div_nat_cpow hρ, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
    simp [Complex.zero_cpow hρ0]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hkey := polyaT_zeta_term_eq n hn' 4 ρ
    simp only [Nat.cast_ofNat] at hkey
    rw [mul_div_assoc, hkey]

/-- **`B`'s Mellin transform**: `mellin (B:ℝ→ℂ) ((ρ+2)/2) = π^{-(ρ+2)/2}·Γ((ρ+2)/2)·ζ(ρ)`, for
`1 < ρ.re`. -/
theorem mellin_polyaB_eq (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin (fun t => (polyaB t : ℂ)) ((ρ + 2) / 2)
      = (Real.pi : ℂ) ^ (-((ρ + 2) / 2)) * Complex.Gamma ((ρ + 2) / 2) * riemannZeta ρ := by
  have hs : (0 : ℝ) < ((ρ + 2) / 2).re := by
    have h : ((ρ + 2) / 2).re = (ρ.re + 2) / 2 := by simp
    rw [h]; linarith
  have hq : ∀ n : ℕ, (n : ℂ) ^ 2 = 0 ∨ 0 < (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · left; simp
    · right; positivity
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (n : ℂ) ^ 2 * ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * t) : ℝ) : ℂ))
        ((polyaB t : ℝ) : ℂ) := fun t ht => hasSum_polyaB ht
  have h_sum : Summable (fun n : ℕ => ‖(n : ℂ) ^ 2‖ / ((n : ℝ) ^ 2) ^ ((ρ + 2) / 2).re) := by
    have heq : ((ρ + 2) / 2).re = (ρ.re + 2) / 2 := by simp
    rw [heq]
    have hexp : ∀ n : ℕ, ‖(n : ℂ) ^ 2‖ / ((n : ℝ) ^ 2) ^ ((ρ.re + 2) / 2) = (n : ℝ) ^ (-ρ.re) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
        rw [Real.zero_rpow (by linarith : -ρ.re ≠ 0)]
      · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : ‖(n:ℂ)^2‖ = (n:ℝ)^(2:ℝ) := by
          rw [norm_pow, Complex.norm_natCast, ← Real.rpow_natCast (n:ℝ) 2]
          norm_num
        have h2 : ((n:ℝ)^2 : ℝ) = (n:ℝ)^(2:ℝ) := by
          rw [← Real.rpow_natCast (n:ℝ) 2]; norm_num
        rw [h1, h2, ← Real.rpow_mul hnpos.le, ← Real.rpow_sub hnpos]
        congr 1
        ring
    simp_rw [hexp]
    apply Real.summable_nat_rpow.mpr
    linarith
  have hmain := hasSum_mellin_pi_mul hq hs hF h_sum
  rw [← hmain.tsum_eq, zeta_eq_tsum_one_div_nat_cpow hρ, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
    simp [Complex.zero_cpow hρ0]
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hkey := polyaT_zeta_term_eq n hn' 2 ρ
    simp only [Nat.cast_ofNat] at hkey
    rw [mul_div_assoc, hkey]

/-! ## §5. `PhiLog`'s decomposition into `polyaA`, `polyaB`, and the closed form for `Re ρ > 1` -/

/-- **`PhiLog`'s decomposition**, for `t > 0`: `PhiLog t = 2π²t^{9/4}A(t) - 3πt^{5/4}B(t)` —
Φ's own series (§1) rewritten at `w = log t / 2` and regrouped by weight (`n⁴` vs `n²`). -/
theorem phiLog_eq_combination {t : ℝ} (ht : 0 < t) :
    PhiLog t = 2 * (Real.pi:ℂ)^2 * (t:ℂ) ^ (9/4:ℂ) * (polyaA t : ℂ)
      - 3 * (Real.pi:ℂ) * (t:ℂ) ^ (5/4:ℂ) * (polyaB t : ℂ) := by
  unfold PhiLog
  set w : ℝ := Real.log t / 2 with hwdef
  have he2w : Real.exp (2 * w) = t := by
    rw [hwdef, show 2 * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht]
  have he9w2 : Real.exp (9 * w / 2) = t ^ (9/4 : ℝ) := by
    rw [Real.rpow_def_of_pos ht, hwdef]; congr 1; ring
  have he5w2 : Real.exp (5 * w / 2) = t ^ (5/4 : ℝ) := by
    rw [Real.rpow_def_of_pos ht, hwdef]; congr 1; ring
  have hPhi_eq : Phi w = ∑' n : ℕ,
      (2 * Real.pi^2 * (n:ℝ)^4 * t^(9/4:ℝ) - 3 * Real.pi * (n:ℝ)^2 * t^(5/4:ℝ))
        * Real.exp (-(Real.pi * (n:ℝ)^2 * t)) := by
    unfold Phi
    rw [he9w2, he5w2, he2w]
  have hsplit : (∑' n : ℕ,
      (2 * Real.pi^2 * (n:ℝ)^4 * t^(9/4:ℝ) - 3 * Real.pi * (n:ℝ)^2 * t^(5/4:ℝ))
        * Real.exp (-(Real.pi * (n:ℝ)^2 * t)))
      = 2 * Real.pi^2 * t^(9/4:ℝ) * polyaA t - 3 * Real.pi * t^(5/4:ℝ) * polyaB t := by
    have hexpeq : ∀ n : ℕ, Real.exp (-(Real.pi * (n:ℝ)^2 * t)) = Real.exp (-Real.pi * (n:ℝ)^2 * t) :=
      fun n => by congr 1; ring
    simp only [hexpeq]
    unfold polyaA polyaB
    have hsA : Summable (fun n : ℕ => 2 * Real.pi^2 * t^(9/4:ℝ) * ((n:ℝ)^4 * Real.exp (-Real.pi * (n:ℝ)^2 * t))) :=
      (polyaT_summable_pow 4 ht).mul_left _
    have hsB : Summable (fun n : ℕ => 3 * Real.pi * t^(5/4:ℝ) * ((n:ℝ)^2 * Real.exp (-Real.pi * (n:ℝ)^2 * t))) :=
      (polyaT_summable_pow 2 ht).mul_left _
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsA.tsum_sub hsB]
    apply tsum_congr
    intro n
    ring
  rw [hPhi_eq, hsplit]
  have hcast9 : ((t^(9/4:ℝ) : ℝ) : ℂ) = (t:ℂ) ^ (9/4:ℂ) := by
    rw [Complex.ofReal_cpow ht.le]; norm_num
  have hcast5 : ((t^(5/4:ℝ) : ℝ) : ℂ) = (t:ℂ) ^ (5/4:ℂ) := by
    rw [Complex.ofReal_cpow ht.le]; norm_num
  push_cast [hcast9, hcast5]
  ring

/-! ## §6. `mellinWindow Phi ρ = (1/2)·xi ρ` for `Re ρ > 1` (Steps 1–4 of the mandate) -/

/-- Integrability-from-nonzero-value: if a Mellin transform's VALUE is known and nonzero, the
transform is convergent — `MeasureTheory.integral_undef`'s contrapositive, no separate
majorant argument needed. -/
private theorem polyaT_mellinConvergent_of_ne_zero {f : ℝ → ℂ} {s : ℂ} (hval : mellin f s ≠ 0) :
    MellinConvergent f s := by
  by_contra h
  exact hval (MeasureTheory.integral_undef h)

private theorem polyaT_Gamma_ne_zero {w : ℂ} (hw : 0 < w.re) : Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero (fun m hm => by
    have hre : w.re = -(m:ℝ) := by rw [hm]; simp
    linarith [Nat.cast_nonneg (α := ℝ) m])

private theorem polyaT_cpow_ne_zero {w : ℂ} : (Real.pi:ℂ) ^ w ≠ 0 :=
  fun h => (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.cpow_eq_zero_iff _ _ |>.mp h).1

/-- **`polyaA`'s Mellin transform is convergent** at `(ρ+4)/2`, `Re ρ > 1`. -/
theorem mellinConvergent_polyaA (ρ : ℂ) (hρ : 1 < ρ.re) :
    MellinConvergent (fun t => (polyaA t : ℂ)) ((ρ + 4) / 2) := by
  apply polyaT_mellinConvergent_of_ne_zero
  rw [mellin_polyaA_eq ρ hρ]
  have hΓ : Complex.Gamma ((ρ+4)/2) ≠ 0 := by
    apply polyaT_Gamma_ne_zero
    have : ((ρ+4)/2).re = (ρ.re + 4)/2 := by simp
    rw [this]; linarith
  exact mul_ne_zero (mul_ne_zero polyaT_cpow_ne_zero hΓ) (riemannZeta_ne_zero_of_one_lt_re hρ)

/-- **`polyaB`'s Mellin transform is convergent** at `(ρ+2)/2`, `Re ρ > 1`. -/
theorem mellinConvergent_polyaB (ρ : ℂ) (hρ : 1 < ρ.re) :
    MellinConvergent (fun t => (polyaB t : ℂ)) ((ρ + 2) / 2) := by
  apply polyaT_mellinConvergent_of_ne_zero
  rw [mellin_polyaB_eq ρ hρ]
  have hΓ : Complex.Gamma ((ρ+2)/2) ≠ 0 := by
    apply polyaT_Gamma_ne_zero
    have : ((ρ+2)/2).re = (ρ.re + 2)/2 := by simp
    rw [this]; linarith
  exact mul_ne_zero (mul_ne_zero polyaT_cpow_ne_zero hΓ) (riemannZeta_ne_zero_of_one_lt_re hρ)

/-- **`mellin PhiLog s` splits** into the `polyaA`/`polyaB` combination — the pointwise
decomposition (`phiLog_eq_combination`) integrated, split via `MeasureTheory.integral_sub`
(licensed by `mellinConvergent_polyaA`/`_polyaB` — the nonzero-value trick above). -/
theorem mellin_phiLog_eq_combination (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellin PhiLog ((ρ - 1/2) / 2)
      = 2 * (Real.pi:ℂ)^2 * mellin (fun t => (polyaA t : ℂ)) ((ρ + 4) / 2)
        - 3 * (Real.pi:ℂ) * mellin (fun t => (polyaB t : ℂ)) ((ρ + 2) / 2) := by
  set s : ℂ := (ρ - 1/2) / 2 with hsdef
  have hsA : s + 9/4 = (ρ + 4) / 2 := by rw [hsdef]; ring
  have hsB : s + 5/4 = (ρ + 2) / 2 := by rw [hsdef]; ring
  rw [← hsA, ← hsB]
  have hMCA : MellinConvergent (fun t => (polyaA t : ℂ)) (s + 9/4) := by
    rw [hsA]; exact mellinConvergent_polyaA ρ hρ
  have hMCB : MellinConvergent (fun t => (polyaB t : ℂ)) (s + 5/4) := by
    rw [hsB]; exact mellinConvergent_polyaB ρ hρ
  unfold mellin
  rw [show (∫ t in Set.Ioi (0:ℝ), (t:ℂ) ^ (s - 1) • PhiLog t)
      = ∫ t in Set.Ioi (0:ℝ), (t:ℂ) ^ (s - 1) •
          (2 * (Real.pi:ℂ)^2 * (t:ℂ) ^ (9/4:ℂ) * (polyaA t : ℂ)
            - 3 * (Real.pi:ℂ) * (t:ℂ) ^ (5/4:ℂ) * (polyaB t : ℂ))
      from MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
        by rw [phiLog_eq_combination ht])]
  have hpt : ∀ t ∈ Set.Ioi (0:ℝ), (t:ℂ) ^ (s - 1) •
        (2 * (Real.pi:ℂ)^2 * (t:ℂ) ^ (9/4:ℂ) * (polyaA t : ℂ)
          - 3 * (Real.pi:ℂ) * (t:ℂ) ^ (5/4:ℂ) * (polyaB t : ℂ))
      = 2 * (Real.pi:ℂ)^2 * ((t:ℂ) ^ ((s + 9/4) - 1) • (polyaA t : ℂ))
        - 3 * (Real.pi:ℂ) * ((t:ℂ) ^ ((s + 5/4) - 1) • (polyaB t : ℂ)) := by
    intro t ht
    have htne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [smul_eq_mul]
    rw [show (t:ℂ) ^ ((s + 9/4) - 1) = (t:ℂ) ^ (s - 1) * (t:ℂ) ^ (9/4:ℂ) from by
        rw [← Complex.cpow_add _ _ htne]; congr 1; ring,
      show (t:ℂ) ^ ((s + 5/4) - 1) = (t:ℂ) ^ (s - 1) * (t:ℂ) ^ (5/4:ℂ) from by
        rw [← Complex.cpow_add _ _ htne]; congr 1; ring]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_sub (hMCA.const_mul _) (hMCB.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **Steps 1–4, closed**: `mellinWindow Φ ρ = (1/2)·xi ρ`, unconditionally on `Re ρ > 1`. -/
theorem mellinWindow_phi_eq_half_xi_ge1 (ρ : ℂ) (hρ : 1 < ρ.re) :
    mellinWindow Phi ρ = (1/2 : ℂ) * Xi.xi ρ := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; norm_num at hρ
  have hz0 : ρ/2 ≠ 0 := by intro h; apply hρ0; linear_combination 2*h
  have hz1 : ρ/2 + 1 ≠ 0 := by
    intro h
    have hρeq : ρ = -2 := by linear_combination 2*h
    rw [hρeq] at hρ; norm_num at hρ
  have hGamma2 : Complex.Gamma ((ρ+4)/2) = (ρ/2+1)*(ρ/2)*Complex.Gamma (ρ/2) := by
    have step1 : Complex.Gamma ((ρ+4)/2) = Complex.Gamma ((ρ/2+1)+1) := by congr 1; ring
    rw [step1, Complex.Gamma_add_one _ hz1, Complex.Gamma_add_one _ hz0]
    ring
  have hGamma1 : Complex.Gamma ((ρ+2)/2) = (ρ/2)*Complex.Gamma (ρ/2) := by
    have step1 : Complex.Gamma ((ρ+2)/2) = Complex.Gamma ((ρ/2)+1) := by congr 1; ring
    rw [step1, Complex.Gamma_add_one _ hz0]
  have hpine : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi2 : (Real.pi:ℂ)^2 * (Real.pi:ℂ) ^ (-((ρ+4)/2)) = (Real.pi:ℂ) ^ (-ρ/2) := by
    rw [← Complex.cpow_natCast (Real.pi:ℂ) 2, ← Complex.cpow_add _ _ hpine]
    congr 1; push_cast; ring
  have hpi1 : (Real.pi:ℂ) * (Real.pi:ℂ) ^ (-((ρ+2)/2)) = (Real.pi:ℂ) ^ (-ρ/2) := by
    nth_rewrite 1 [show (Real.pi:ℂ) = (Real.pi:ℂ) ^ (1:ℂ) from (Complex.cpow_one _).symm]
    rw [← Complex.cpow_add _ _ hpine]
    congr 1; ring
  have hcompleted : completedRiemannZeta ρ = (Real.pi:ℂ) ^ (-ρ/2) * Complex.Gamma (ρ/2) * riemannZeta ρ := by
    rw [completedZeta_eq_tsum_of_one_lt_re hρ, zeta_eq_tsum_one_div_nat_cpow hρ]
  rw [mellinWindow_eq_mellin ρ, mellin_phiLog_eq_combination ρ hρ, mellin_polyaA_eq ρ hρ,
    mellin_polyaB_eq ρ hρ, hGamma2, hGamma1, Xi.xi_eq_completed hρ0 hρ1, hcompleted]
  linear_combination (Complex.Gamma (ρ/2) * riemannZeta ρ * (ρ/2+1) * (ρ/2)) * hpi2
    - (Complex.Gamma (ρ/2) * riemannZeta ρ * (3/2) * (ρ/2)) * hpi1

/-! ## §7. `PhiLog`'s decay, both ends: `Differentiable ℂ (mellin PhiLog)` everywhere

Standing on `Mathlib.Analysis.MellinTransform.mellin_differentiableAt_of_isBigO_rpow_exp` — the
route the mandate points to for "analyticity for free". Φ's own reflection symmetry
(`PolyaKernelSchwartz.polya_even`) gives `PhiLog(1/t) = PhiLog(t)`, so the near-0 decay is
EXACTLY the at-∞ decay reparametrized — one `IsBigO.comp_tendsto` along `t ↦ 1/t`
(`tendsto_inv_nhdsGT_zero`) reuses the whole at-∞ estimate for the near-0 one, at every `b`. -/

private theorem polyaT_phiLog_symm {t : ℝ} (_ht : 0 < t) : PhiLog t⁻¹ = PhiLog t := by
  unfold PhiLog
  rw [show Real.log t⁻¹ / 2 = -(Real.log t / 2) from by rw [Real.log_inv]; ring, polya_even]

/-- **At-∞ decay**: `PhiLog =O[atTop] exp(-·)` — Φ's double-exponential bound
(`polya_decay_two_sided`) beats any single exponential (`isLittleO_rpow_exp_pos_mul_atTop`). -/
theorem polyaT_phiLog_isBigO_atTop : PhiLog =O[Filter.atTop] (fun t : ℝ => Real.exp (-t)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : 0 ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    nlinarith [abs_nonneg (Phi 0), Real.exp_pos (9 * |(0:ℝ)| / 2), Real.exp_pos (-Real.pi * Real.exp (2 * |(0:ℝ)|)),
      mul_pos (Real.exp_pos (9 * |(0:ℝ)| / 2)) (Real.exp_pos (-Real.pi * Real.exp (2 * |(0:ℝ)|)))]
  have hlo := isLittleO_rpow_exp_pos_mul_atTop (9/4:ℝ) (b := Real.pi/2) (by positivity)
  have hev := hlo.def (show (0:ℝ) < 1 from one_pos)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C + 1, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (1:ℝ)] with t htev htge1
  have ht0 : (0:ℝ) < t := lt_of_lt_of_le one_pos htge1
  have hw0 : (0:ℝ) ≤ Real.log t / 2 := by
    apply div_nonneg (Real.log_nonneg htge1) (by norm_num)
  have habsw : |Real.log t / 2| = Real.log t / 2 := abs_of_nonneg hw0
  have he2w : Real.exp (2 * (Real.log t / 2)) = t := by
    rw [show 2 * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht0]
  have he9w2 : Real.exp (9 * (Real.log t / 2) / 2) = t ^ (9/4:ℝ) := by
    rw [Real.rpow_def_of_pos ht0]; congr 1; ring
  have hPhib := hC (Real.log t / 2)
  rw [habsw, he9w2, he2w] at hPhib
  have hnormPhi : ‖PhiLog t‖ = |Phi (Real.log t / 2)| := by
    unfold PhiLog; rw [Complex.norm_real, Real.norm_eq_abs]
  have hnormExp : ‖Real.exp (-t)‖ = Real.exp (-t) := Real.norm_of_nonneg (Real.exp_pos _).le
  rw [hnormPhi, hnormExp]
  have htevb : t ^ (9/4:ℝ) ≤ Real.exp (Real.pi/2 * t) := by
    have := htev
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _), abs_of_pos (Real.exp_pos _)] at this
    exact this
  have hchain : C * (t^(9/4:ℝ) * Real.exp (-Real.pi * t)) ≤ (C+1) * Real.exp (-t) := by
    have step1 : C * (t^(9/4:ℝ) * Real.exp (-Real.pi*t))
        ≤ C * (Real.exp (Real.pi/2*t) * Real.exp (-Real.pi*t)) := by
      apply mul_le_mul_of_nonneg_left _ hCnn
      exact mul_le_mul_of_nonneg_right htevb (Real.exp_pos _).le
    have step2 : Real.exp (Real.pi/2*t) * Real.exp (-Real.pi*t) = Real.exp (-(Real.pi/2)*t) := by
      rw [← Real.exp_add]; congr 1; ring
    have step3 : Real.exp (-(Real.pi/2)*t) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_gt_three]
    calc C * (t^(9/4:ℝ) * Real.exp (-Real.pi*t))
        ≤ C * (Real.exp (Real.pi/2*t) * Real.exp (-Real.pi*t)) := step1
      _ = C * Real.exp (-(Real.pi/2)*t) := by rw [step2]
      _ ≤ C * Real.exp (-t) := by apply mul_le_mul_of_nonneg_left step3 hCnn
      _ ≤ (C+1) * Real.exp (-t) := by nlinarith [Real.exp_pos (-t)]
  calc |Phi (Real.log t / 2)| ≤ C * (t^(9/4:ℝ) * Real.exp (-Real.pi*t)) := hPhib
    _ ≤ (C+1) * Real.exp (-t) := hchain

/-- **Near-0 decay, every `b`**: `PhiLog =O[𝓝[>]0] (·^(-b))` — the reflection symmetry
(`polyaT_phiLog_symm`) reparametrizes the at-∞ estimate. -/
theorem polyaT_phiLog_isBigO_bot (b : ℝ) :
    PhiLog =O[nhdsWithin (0:ℝ) (Set.Ioi 0)] (fun t : ℝ => t ^ (-b)) := by
  obtain ⟨C1, hC1⟩ := Asymptotics.isBigO_iff.mp polyaT_phiLog_isBigO_atTop
  have hC1nn : (0:ℝ) ≤ C1 := by
    obtain ⟨x0, hx0⟩ := hC1.exists
    have hle : (0:ℝ) ≤ C1 * ‖Real.exp (-x0)‖ := le_trans (norm_nonneg _) hx0
    have hpos : (0:ℝ) < ‖Real.exp (-x0)‖ := by
      rw [Real.norm_eq_abs]; exact abs_pos.mpr (Real.exp_pos _).ne'
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hpos]
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-x) ≤ x ^ b := by
    have hlo := (isLittleO_exp_neg_mul_rpow_atTop (a := 1) one_pos b).def (show (0:ℝ) < 1 from one_pos)
    filter_upwards [hlo, Filter.eventually_gt_atTop (0:ℝ)] with x hx hxpos
    have h1 : ‖Real.exp (-(1:ℝ) * x)‖ ≤ 1 * ‖x ^ b‖ := hx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, neg_one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at h1
  have hev : ∀ᶠ x : ℝ in Filter.atTop, ‖PhiLog x‖ ≤ C1 * x ^ b := by
    filter_upwards [hC1, hev2] with x hx1 hx2
    calc ‖PhiLog x‖ ≤ C1 * ‖Real.exp (-x)‖ := hx1
      _ = C1 * Real.exp (-x) := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ C1 * x ^ b := mul_le_mul_of_nonneg_left hx2 hC1nn
  have hpull := tendsto_inv_nhdsGT_zero.eventually hev
  rw [Asymptotics.isBigO_iff]
  refine ⟨C1, ?_⟩
  filter_upwards [hpull, self_mem_nhdsWithin] with t ht htpos
  rw [← polyaT_phiLog_symm htpos]
  have heq : ‖t ^ (-b)‖ = (t⁻¹) ^ b := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg htpos.le _), Real.rpow_neg htpos.le,
      Real.inv_rpow htpos.le]
  rw [heq]
  exact ht

private theorem polyaT_phiLog_locallyIntegrable : LocallyIntegrableOn PhiLog (Set.Ioi (0:ℝ)) := by
  have hcont : ContinuousOn PhiLog (Set.Ioi (0:ℝ)) := by
    have hlog : ContinuousOn (fun t : ℝ => Real.log t / 2) (Set.Ioi (0:ℝ)) :=
      (Real.continuousOn_log.mono (fun x hx => (Set.mem_compl_singleton_iff.mpr hx.ne'))).div_const 2
    exact Complex.continuous_ofReal.comp_continuousOn (polya_smooth.continuous.comp_continuousOn hlog)
  exact hcont.locallyIntegrableOn measurableSet_Ioi

/-- **Analyticity everywhere**: `mellin PhiLog` is complex-differentiable on all of `ℂ`. -/
theorem mellin_phiLog_differentiable : Differentiable ℂ (mellin PhiLog) := by
  intro s
  have hatTop : PhiLog =O[Filter.atTop] (fun t : ℝ => Real.exp (-(1:ℝ) * t)) := by
    simpa using polyaT_phiLog_isBigO_atTop
  exact mellin_differentiableAt_of_isBigO_rpow_exp one_pos polyaT_phiLog_locallyIntegrable
    hatTop (polyaT_phiLog_isBigO_bot (s.re - 1)) (by linarith)

/-- **`mellinWindow Φ` is entire.** -/
theorem mellinWindow_phi_differentiable : Differentiable ℂ (fun ρ : ℂ => mellinWindow Phi ρ) := by
  have heq : (fun ρ : ℂ => mellinWindow Phi ρ)
      = (fun ρ : ℂ => (1/2:ℂ) * mellin PhiLog ((ρ - 1/2) / 2)) := funext mellinWindow_eq_mellin
  rw [heq]
  have haff : Differentiable ℂ (fun ρ : ℂ => (ρ - 1/2) / 2) := by fun_prop
  exact (mellin_phiLog_differentiable.comp haff).const_mul _

/-! ## §8. The identity theorem — `PolyaTransform` unconditionally, and the consequences

Standing on `AnalyticOnNhd.eq_of_eventuallyEq` (`Mathlib/Analysis/Analytic/Uniqueness.lean:236`,
via `PreconnectedSpace ℂ`): both sides are entire (`mellinWindow_phi_differentiable`,
`Xi.xi_differentiable`) and agree on the OPEN set `{ρ | 1 < ρ.re}` (a neighborhood of `ρ₀ = 2`)
by `mellinWindow_phi_eq_half_xi_ge1` — simpler than the mandate's anticipated
`frequently_eq`/real-ray route, since the region of agreement here is open, not a discrete ray. -/

/-- **Item 2's identity, unconditionally**: `mellinWindow Φ ρ = (1/2)·xi ρ` for EVERY `ρ : ℂ`. -/
theorem polyaTransform_holds : PolyaTransform := by
  unfold PolyaTransform
  have hf : AnalyticOnNhd ℂ (fun ρ : ℂ => mellinWindow Phi ρ) Set.univ :=
    fun z _ => mellinWindow_phi_differentiable.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun ρ : ℂ => (1/2 : ℂ) * Xi.xi ρ) Set.univ :=
    fun z _ => (Xi.xi_differentiable.const_mul (1/2 : ℂ)).analyticAt z
  have hopen : IsOpen {ρ : ℂ | 1 < ρ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2:ℂ) ∈ {ρ : ℂ | 1 < ρ.re} := by norm_num
  have heq : (fun ρ : ℂ => mellinWindow Phi ρ) =ᶠ[nhds (2:ℂ)] (fun ρ : ℂ => (1/2 : ℂ) * Xi.xi ρ) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) (fun ρ hρ => mellinWindow_phi_eq_half_xi_ge1 ρ hρ)
  exact fun ρ => congrFun (hf.eq_of_eventuallyEq hg heq) ρ

/-- **Item 3's `IsNullOnZeros`, unconditionally.** -/
theorem polya_isNullOnZeros : IsNullOnZeros Phi := polya_isNullOnZeros_of_transform polyaTransform_holds

/-- **Item 3's cut identity, unconditionally.** -/
theorem polya_cutIdentity_unconditional {I : Set ℝ} (hI : MeasurableSet I) :
    zeroForm (cutIn Phi I) = zeroForm (cutOut Phi I) :=
  polya_cutIdentity_of_transform polyaTransform_holds hI

/-- **Item 4's ground-energy upper bound, unconditionally.** -/
theorem groundEnergy_le_tail_unconditional {x : ℝ} (hx : 1 < x)
    {χ : ℝ → ℝ} (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχeven : ∀ w, χ (-w) = χ w)
    (hχsupp : ∀ w, Real.log x / 2 < |w| → χ w = 0) (hχbound : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hmass : mass (fun w => Phi w * χ w) ≠ 0) :
    KappaNoncollapsing.groundEnergy x
      ≤ zeroForm (fun w => Phi w * (1 - χ w)) / mass (fun w => Phi w * χ w) :=
  groundEnergy_le_tail_of_transform hx polyaTransform_holds hχsmooth hχeven hχsupp hχbound hmass

end RiemannHypothesis.PolyaKernel
