/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.PolyaProbability
import RiemannHypothesis.ExplicitFormula
import RiemannHypothesis.PolyaTransform

/-!
# `RHClose.PhiInvolution` — the involution `u ↦ -u` on Pólya's kernel, and the pole moment

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## The search run (terms shown) and WHAT IT FOUND ALREADY PROVED

Terms swept across `SpherePacking/`, vendored Mathlib, `ClassicalRH/` (incl. `Confluence/`),
`PrimeNumberTheoremAnd/`, `RiemannHypothesis/`, `RHClose/`: `polya_even`, `Phi_even`,
`PolyaEven`, `Even Phi`, `Phi (-`, `psi_S_transform`, `psiInv1`, `jacobiTheta`,
`functional_equation`, `mellinWindow_reflect`, `mellinWindow_critical_of_even`, `poleMoment`,
`poleMoment.*cosh`, `cosh_moment`, `Real.cosh`, `Real.sinh`, `integral.*sinh`,
`odd.*integral_eq_zero`, `integral_neg_eq_self`, `integral_comp_neg`, `measurePreserving_neg`,
`of_even`, `Function.Even`, `_odd`.

**The mandate's steps 1–3 are ALREADY IN THE TREE. This file does not rebuild them; it cites
them and records only what the sweep showed to be genuinely absent.**

* **Step 1 (Φ's functional equation) and step 2 (evenness) — PROVED, not new.**
  `RiemannHypothesis.PolyaKernel.polya_even` (`RiemannHypothesis/PolyaKernelSchwartz.lean:857`):
  `Phi (-u) = Phi u`. The shape the mandate anticipated, `Φ(-u) = factor·Φ(u) + correction`,
  comes out with **factor `1` and correction `0`** — there is no surviving correction term at
  the level of `Φ`. This is NOT because Jacobi's law is correction-free: at the level of `ψ`
  the elementary correction is real and nonzero, `psi_S_transform (:507)`
  `ψ(1/t) = √t·ψ(t) + (√t-1)/2`, and it survives BOTH differentiations (`psiInv1_eq (:754)`,
  `psiInv1_deriv_eq (:834)` keep `1/(4√t)` and `-1/(8 t^{3/2})` pieces). It is the SPECIFIC
  combination `Φ = 3t^{5/4}ψ'(t) + 2t^{9/4}ψ''(t)` (`phi_eq_psiD (:684)`) that annihilates it —
  visible as the closing `linear_combination (w^4/4)*hE1 + (1/4)*hE2` of `polya_even`. So the
  correction cancels exactly; it does not fail to appear.
* **Step 3 (transfer to `poleMoment`) for a COMPACT window — PROVED, not new.**
  `RiemannHypothesis.WindowL2.poleMoment_eq_integral_cosh` (`RiemannHypothesis/WindowL2.lean:212`):
  `IsWindow x g → poleMoment g = ∫ w, g w * cosh (w/2)`; and `Φ·f` IS an `IsWindow` when `f` is
  (`RHClose.PolyaWeightedEnergyLimit:39`). The same fact in measure language is
  `RHClose.PolyaProbability.integral_polyaMeasure_eq_four_poleMoment` — the probability density
  `4·cosh(w/2)·Φ(w)` (`polyaDensity`) with total mass one (`integral_polyaDensity`).
  The Mellin-level form of the same reflection is `RiemannHypothesis.mellinWindow_reflect`
  (`RiemannHypothesis/ExplicitFormula.lean:141`): `mellinWindow g (1-ρ) = mellinWindow g ρ`
  for even `g`, with no integrability hypothesis.

## What the sweep showed ABSENT, and what this file therefore adds

Every existing pole-moment/`cosh` identity in the three corpora is obtained **through compact
support** — `WindowL2` via `Continuous.integrable_of_hasCompactSupport`, `Payment` via
`mirrorBump`, `PolyaProbability` via `window_hasCompactSupport` (and its general-even helper
`integral_exp_pos_eq_neg_of_even` is `private`, hence not importable). No statement anywhere
covers an even factor that is NOT compactly supported, and no statement anywhere records the
vanishing of the odd half against `Φ`. This file adds exactly those, all EXACT:

1. `integral_exp_neg_half_eq_exp_half` — `∫ g e^{-w/2} = ∫ g e^{+w/2}` for ANY even `g`.
   **No integrability hypothesis** (Mathlib's Bochner convention plus `integral_neg_eq_self`).
   Public twin of `RHClose.PolyaProbability.integral_exp_pos_eq_neg_of_even` (`private` there).
2. `integral_mul_sinh_eq_zero` — `∫ g(w)·sinh(w/2) dw = 0` for ANY even `g`, **no integrability
   hypothesis**. This is THE exact cancellation behind step 3: the pole weight splits as
   `e^{-w/2} = cosh(w/2) - sinh(w/2)` and the odd half dies identically. The technique is
   `RiemannHypothesis.Payment.integral_cosh_sinh_bump`'s (`RiemannHypothesis/Payment.lean:139`),
   there applied only to `cosh·sinh·mirrorBump`; the statement for `Φ·f` is new.
3. `poleMoment_eq_integral_cosh_of_even` — `poleMoment g = ∫ g(w)·cosh(w/2) dw` for even `g`
   under the single NAMED hypothesis `Integrable (fun w => g w * exp (-w/2))`. Off compact
   support this hypothesis is not free, so it is carried explicitly (never a `sorry`); the
   companion integrability of `g·e^{+w/2}` is DERIVED from it by neg-invariance, not assumed.
4. The `Φ·f` specializations, and the `f ≡ 1` case — which no window lemma can reach, since the
   constant function is even but not compactly supported: `∫ Φ(w)·cosh(w/2) dw = 1/4` and
   `∫ Φ(w)·sinh(w/2) dw = 0`. (The first agrees with the tree's `integral_polyaDensity`,
   `∫ 4·cosh(w/2)·Φ = 1`, by a disjoint route — a cross-check, not a new constant.)
5. `xi_one_sub_of_polya` — ξ's functional equation `ξ(1-ρ) = ξ(ρ)` read off the kernel's
   evenness through `polyaTransform_holds`. A CROSS-CHECK of the identity's calibration against
   the tree's independently proved `RiemannHypothesis.xi_one_sub`, not a new theorem.

## Step 4 — stated, deliberately NOT proved

`WeilFormPolyaCoshPole` records what §3 gives for `weilForm x (Φ·f)`: the pole leg becomes the
square of the `cosh`-moment. Per the mandate this is stated as a named `Prop` and left unproved.

## Honesty

No inequality is produced anywhere in this file; every numbered statement above is an identity.
Nothing assumes RH, `SharpGap`, `PolyaGap`, `StabilityHypothesis` or any equivalent. Nothing is
`sorry`, no new `axiom`, no `native_decide`. Residual analytic content appears only as the named
integrability hypothesis of (3). Tier: Theorem-grade (composes Mathlib and the tree; the
`#print axioms` lines below show the standard trio only, plus — for the declarations that route
through `weil_criterion_windows`-free material — nothing else).
-/

namespace RHClose.PhiInvolution

open MeasureTheory
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.PolyaKernel RiemannHypothesis.Xi

noncomputable section

/-! ## §1. Steps 1 and 2 — cited, not rebuilt

`Phi (-u) = Phi u`: factor `1`, correction `0`. See the module docstring for why the
`(√t-1)/2` of Jacobi's law leaves no trace in `Φ`. -/

/-- **Step 1 + step 2, as already proved in the tree.** The involution `t ↦ 1/t`, which is
`u ↦ -u` under `t = e^{2u}`, acts trivially on Pólya's kernel: the elementary factor is `1` and
the elementary correction is `0`. This is `RiemannHypothesis.PolyaKernel.polya_even`
(`RiemannHypothesis/PolyaKernelSchwartz.lean:857`), restated here only to name the step. -/
theorem phi_involution (u : ℝ) : Phi (-u) = Phi u := polya_even u

/-- `Φ·f` is even whenever `f` is — the pointwise input to every reflection below. -/
theorem phi_mul_even {f : ℝ → ℝ} (hf : ∀ w, f (-w) = f w) (w : ℝ) :
    Phi (-w) * f (-w) = Phi w * f w := by
  rw [polya_even, hf]

/-! ## §2. The reflection identities for a general even factor — no compact support

Both statements here are unconditional: Mathlib's Bochner integral is defined for every
function, and `integral_neg_eq_self` is a statement about the neg-invariance of Lebesgue
measure, not about integrability. -/

/-- **The two pole weights have the same moment against any even `g`**:
`∫ g(w) e^{-w/2} dw = ∫ g(w) e^{+w/2} dw`. No integrability hypothesis.
Public twin of the `private` `RHClose.PolyaProbability.integral_exp_pos_eq_neg_of_even`. -/
theorem integral_exp_neg_half_eq_exp_half {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) :
    (∫ w : ℝ, g w * Real.exp (-w / 2)) = ∫ w : ℝ, g w * Real.exp (w / 2) := by
  have h := integral_neg_eq_self (fun w : ℝ => g w * Real.exp (w / 2)) volume
  simp only [hg] at h
  exact h

/-- **The odd half dies — the exact cancellation of the whole file.**
`∫ g(w)·sinh(w/2) dw = 0` for every even `g`, with NO integrability hypothesis: the integrand
is odd, and `∫ F = ∫ F∘neg = -∫ F` in Mathlib's convention. Technique from
`RiemannHypothesis.Payment.integral_cosh_sinh_bump` (`RiemannHypothesis/Payment.lean:139`). -/
theorem integral_mul_sinh_eq_zero {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) :
    (∫ w : ℝ, g w * Real.sinh (w / 2)) = 0 := by
  have hodd : ∀ w : ℝ, g (-w) * Real.sinh (-w / 2) = -(g w * Real.sinh (w / 2)) := by
    intro w
    rw [hg w, neg_div, Real.sinh_neg]
    ring
  have h1 : (∫ w : ℝ, g (-w) * Real.sinh (-w / 2)) = ∫ w : ℝ, g w * Real.sinh (w / 2) :=
    integral_neg_eq_self (fun w : ℝ => g w * Real.sinh (w / 2)) volume
  have h2 : (∫ w : ℝ, g (-w) * Real.sinh (-w / 2)) = -∫ w : ℝ, g w * Real.sinh (w / 2) := by
    simp_rw [hodd]
    exact integral_neg (fun w : ℝ => g w * Real.sinh (w / 2))
  linarith [h1.symm.trans h2]

/-- **Neg-invariance transfers integrability across the two pole weights**: for even `g`,
integrability of `g·e^{-w/2}` gives integrability of `g·e^{+w/2}`. Derived, never assumed. -/
theorem integrable_exp_half_of_even {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w)
    (hint : Integrable (fun w : ℝ => g w * Real.exp (-w / 2))) :
    Integrable (fun w : ℝ => g w * Real.exp (w / 2)) := by
  have hcomp : Integrable (fun w : ℝ => g (-w) * Real.exp (-w / 2)) := by
    refine hint.congr ?_
    filter_upwards with w
    rw [hg w]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
    hcomp
  refine h.congr ?_
  filter_upwards with w
  simp

/-- **Step 3, for a general even factor.** `poleMoment g = ∫ g(w)·cosh(w/2) dw`: the pole weight
`e^{-w/2}` may be replaced by its even part, because the odd part contributes `0`
(`integral_mul_sinh_eq_zero`). Generalizes `RiemannHypothesis.WindowL2.poleMoment_eq_integral_cosh`
off compact support; the integrability of `g·e^{-w/2}` is the single NAMED residual hypothesis. -/
theorem poleMoment_eq_integral_cosh_of_even {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w)
    (hint : Integrable (fun w : ℝ => g w * Real.exp (-w / 2))) :
    poleMoment g = ∫ w : ℝ, g w * Real.cosh (w / 2) := by
  have hint' : Integrable (fun w : ℝ => g w * Real.exp (w / 2)) :=
    integrable_exp_half_of_even hg hint
  have hrefl := integral_exp_neg_half_eq_exp_half hg
  have hcosh : (fun w : ℝ => g w * Real.cosh (w / 2))
      = fun w : ℝ => (g w * Real.exp (w / 2) + g w * Real.exp (-w / 2)) / 2 := by
    funext w
    rw [Real.cosh_eq]
    ring_nf
  unfold poleMoment
  rw [hcosh, integral_div, integral_add hint' hint, ← hrefl]
  ring

/-! ## §3. The `Φ·f` specializations — the mandate's step 3 -/

/-- **The odd half dies against `Φ·f`**, for every even `f`, with no integrability hypothesis
and no support hypothesis: `∫ Φ(w) f(w) sinh(w/2) dw = 0`. -/
theorem integral_phi_mul_sinh_eq_zero {f : ℝ → ℝ} (hf : ∀ w, f (-w) = f w) :
    (∫ w : ℝ, Phi w * f w * Real.sinh (w / 2)) = 0 :=
  integral_mul_sinh_eq_zero (g := fun w => Phi w * f w) (fun w => phi_mul_even hf w)

/-- **The two pole weights agree against `Φ·f`**, unconditionally. -/
theorem integral_phi_mul_exp_neg_half_eq_exp_half {f : ℝ → ℝ} (hf : ∀ w, f (-w) = f w) :
    (∫ w : ℝ, Phi w * f w * Real.exp (-w / 2)) = ∫ w : ℝ, Phi w * f w * Real.exp (w / 2) :=
  integral_exp_neg_half_eq_exp_half (g := fun w => Phi w * f w) (fun w => phi_mul_even hf w)

/-- **STEP 3, EXACT.** For every even `f` with `Φ·f·e^{-w/2}` integrable,
`poleMoment (Φ·f) = ∫ Φ(w) f(w) cosh(w/2) dw`. No compact support is required. -/
theorem poleMoment_phi_mul_eq_integral_cosh {f : ℝ → ℝ} (hf : ∀ w, f (-w) = f w)
    (hint : Integrable (fun w : ℝ => Phi w * f w * Real.exp (-w / 2))) :
    poleMoment (fun w => Phi w * f w) = ∫ w : ℝ, Phi w * f w * Real.cosh (w / 2) :=
  poleMoment_eq_integral_cosh_of_even (g := fun w => Phi w * f w)
    (fun w => phi_mul_even hf w) hint

/-! ## §4. The factor-free case `f ≡ 1` — out of reach of every window lemma

The constant function is even but not compactly supported, so none of the tree's window
identities apply to it. Integrability comes from `polyaMellinIntegrable_holds`. -/

/-- Reproduction of the `private` `RHClose.PolyaProbability.polya_exp_integrable`
(`RHClose/PolyaProbability.lean:41`) — identical statement and proof, restated because the
original is `private` and hence not importable. -/
private theorem phi_exp_integrable (s : ℂ) :
    Integrable (fun w : ℝ => Phi w * Real.exp ((s.re - 1 / 2) * w)) := by
  refine (polyaMellinIntegrable_holds s).norm.congr ?_
  filter_upwards with w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  rw [abs_of_nonneg (RHClose.PhiPositivity.phiNonneg_holds w)]
  simp [Complex.mul_re]

/-- `Φ·e^{-w/2}` is integrable — the `ρ = 0` instance of `polyaMellinIntegrable_holds`. -/
theorem phi_exp_neg_half_integrable : Integrable (fun w : ℝ => Phi w * Real.exp (-w / 2)) := by
  have hm := phi_exp_integrable (0 : ℂ)
  have heq : (fun w : ℝ => Phi w * Real.exp (((0 : ℂ).re - 1 / 2) * w))
      = fun w : ℝ => Phi w * Real.exp (-w / 2) := by
    funext w
    have hexp : ((0 : ℂ).re - 1 / 2) * w = -w / 2 := by
      simp only [Complex.zero_re]
      ring
    rw [hexp]
  rwa [heq] at hm

/-- **`∫ Φ(w) cosh(w/2) dw = 1/4`** — the `f ≡ 1` case, unreachable from any window lemma.
Stands on `RHClose.PolyaCutoffMoments.poleMoment_Phi` (`poleMoment Φ = 1/4`, itself the `ρ = 0`
value of the transform identity and `Xi.xi_zero`). Cross-checks the tree's
`RHClose.PolyaProbability.integral_polyaDensity` (`∫ 4·cosh(w/2)·Φ = 1`) by a disjoint route. -/
theorem integral_phi_cosh : (∫ w : ℝ, Phi w * Real.cosh (w / 2)) = 1 / 4 := by
  rw [← poleMoment_eq_integral_cosh_of_even (g := Phi) polya_even phi_exp_neg_half_integrable]
  exact RHClose.PolyaCutoffMoments.poleMoment_Phi

/-- **`∫ Φ(w) sinh(w/2) dw = 0`** — the odd companion of `integral_phi_cosh`, unconditional. -/
theorem integral_phi_sinh : (∫ w : ℝ, Phi w * Real.sinh (w / 2)) = 0 :=
  integral_mul_sinh_eq_zero (g := Phi) polya_even

/-! ## §5. The Mellin-level form, and the ξ cross-check -/

/-- The Mellin root of `Φ·f` is `ρ ↦ 1-ρ` invariant for even `f` — `mellinWindow_reflect`
(`RiemannHypothesis/ExplicitFormula.lean:141`) fed by `phi_mul_even`. No integrability. -/
theorem mellinWindow_phi_mul_reflect {f : ℝ → ℝ} (hf : ∀ w, f (-w) = f w) (ρ : ℂ) :
    mellinWindow (fun w => Phi w * f w) (1 - ρ) = mellinWindow (fun w => Phi w * f w) ρ :=
  mellinWindow_reflect (fun w => Phi w * f w) (fun w => phi_mul_even hf w) ρ

/-- **Calibration cross-check**: ξ's functional equation `ξ(1-ρ) = ξ(ρ)` falls out of the
kernel's evenness through `polyaTransform_holds : mellinWindow Φ ρ = (1/2)·ξ ρ`. The tree
already proves this independently (`RiemannHypothesis.xi_one_sub`, from
`completedRiemannZeta₀_one_sub`); agreement is the check that the involution above is the
right one and is correctly normalized. -/
theorem xi_one_sub_of_polya (ρ : ℂ) : xi (1 - ρ) = xi ρ := by
  have h1 := polyaTransform_holds (1 - ρ)
  have h2 := polyaTransform_holds ρ
  have h3 := mellinWindow_reflect Phi polya_even ρ
  have hkey : (1 / 2 : ℂ) * xi (1 - ρ) = (1 / 2 : ℂ) * xi ρ := by
    rw [← h1, ← h2, h3]
  linear_combination 2 * hkey

/-! ## §6. Step 4 — STATED ONLY, per the mandate

What §3 gives for the Weil form of a `Φ`-weighted window: the pole leg `2·M₀²` becomes twice
the square of the `cosh`-moment. Stated as a named `Prop` and deliberately left UNPROVED — the
mandate's step 4 says state and stop. Nothing below claims it. -/

/-- **Step 4, as a named `Prop`.** For an even `f` at level `x`, what the exact pole identity
of §3 would give for `weilForm x (Φ·f)`: the pole leg read as the square of the `cosh`-moment,
the arch and comb legs untouched. NOT proved here. -/
def WeilFormPolyaCoshPole (x : ℝ) (f : ℝ → ℝ) : Prop :=
  weilForm x (fun w => Phi w * f w)
    = 2 * (∫ w : ℝ, Phi w * f w * Real.cosh (w / 2)) ^ 2
      + (1 / Real.pi)
        * (∫ τ in Set.Ioi (0 : ℝ), cosTransform (fun w => Phi w * f w) τ ^ 2 * archKernel τ)
      - 2 * primeComb x (fun w => Phi w * f w)

end

#print axioms RHClose.PhiInvolution.phi_involution
#print axioms RHClose.PhiInvolution.phi_mul_even
#print axioms RHClose.PhiInvolution.integral_exp_neg_half_eq_exp_half
#print axioms RHClose.PhiInvolution.integral_mul_sinh_eq_zero
#print axioms RHClose.PhiInvolution.integrable_exp_half_of_even
#print axioms RHClose.PhiInvolution.poleMoment_eq_integral_cosh_of_even
#print axioms RHClose.PhiInvolution.integral_phi_mul_sinh_eq_zero
#print axioms RHClose.PhiInvolution.integral_phi_mul_exp_neg_half_eq_exp_half
#print axioms RHClose.PhiInvolution.poleMoment_phi_mul_eq_integral_cosh
#print axioms RHClose.PhiInvolution.phi_exp_neg_half_integrable
#print axioms RHClose.PhiInvolution.integral_phi_cosh
#print axioms RHClose.PhiInvolution.integral_phi_sinh
#print axioms RHClose.PhiInvolution.mellinWindow_phi_mul_reflect
#print axioms RHClose.PhiInvolution.xi_one_sub_of_polya
#print axioms RHClose.PhiInvolution.WeilFormPolyaCoshPole

end RHClose.PhiInvolution
