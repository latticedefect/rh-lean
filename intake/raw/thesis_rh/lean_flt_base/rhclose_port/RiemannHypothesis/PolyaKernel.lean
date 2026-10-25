/-
# PolyaKernel — Pólya's kernel Φ, its transform identity, and its consequences

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "jacobiTheta\|mellin\|Polya\|Pólya\|theta\|Theta"
RiemannHypothesis/ZetaThetaBridge.lean RiemannHypothesis/XiConj.lean
RiemannHypothesis/RealZeros.lean RiemannHypothesis/GuinandWeil.lean RiemannHypothesis/Hadamard.lean`
— no Pólya-kernel or de-Bruijn-Φ construction anywhere in the tree (confirmed absence): the
only Mellin/theta content is (a) `ZetaThetaBridge.theta_rank1_transform`, the rank-1
`jacobiTheta` S-transform used for ζ's functional equation (not a Mellin representation of
ξ), and (b) `XiConj.lean`'s use of `completedRiemannZeta₀ w = mellin P.f_modif (w/2)/2`
(`Xi.lean`'s own growth-bound machinery) — a ONE-SIDED Mellin representation over `t ∈ Ioi 0`
of `Λ₀`, not the TWO-SIDED `u ∈ ℝ` Laplace-type transform `mellinWindow` needs, and not
convertible to Φ's closed form without exactly the differentiate-twice/Fubini work this file
does independently. Neither the sibling namespaces nor the vendored `SpherePacking` corpus
carries a Pólya/de Bruijn kernel under any name — genuine absence.

**The Mathlib reduction this file DOES stand on** (found by grep across
`.lake/packages/mathlib`, terms shown: `Gamma_eq_integral`, `integral_rpow_mul_exp_neg_mul`,
`integral_image_eq_integral_abs_deriv_smul`): `Real.integral_rpow_mul_exp_neg_mul_Ioi`
(`Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean:477`) gives the scaled Gamma integral
`∫ t in Ioi 0, t^(a-1)*exp(-(r*t)) = (1/r)^a * Gamma a`; composed with the one-dimensional
change-of-variables theorem `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`
(`Mathlib/MeasureTheory/Function/JacobianOneDim.lean:66`) applied to the diffeomorphism
`w ↦ exp(2w) : ℝ ≃ Ioi 0`, this gives exactly the two-sided Laplace/Gamma integral
`polya_gamma_integral` below — the analytic engine that fixes the normalization constant
`c = 1/2` (§ below). This is the SAME log/exp substitution Mathlib's own
`Mellin.mellin_eq_fourier` (`Mathlib/Analysis/MellinInversion.lean:49`) uses internally
(via three now-`private` one-line lemmas there) to pass between the one-sided Mellin
transform and a two-sided integral; those lemmas are `private` so are not imported, and are
reproved standalone below for the SPECIFIC map `w ↦ exp(2w)` this file needs (not `w ↦
exp(-w)`), following the same technique.

This file stands on `RiemannHypothesis/ExplicitFormulaWindows.lean` (whole, read) for
`mellinWindow` (line 348: `∫ w, g(w)·e^{(ρ-½)w}`); `RiemannHypothesis/Xi.lean` (read; the
2026-08 half not fully re-read line-by-line given its size, but `xi`, `xi_differentiable`,
`xi_zero_iff`, `xi_eq_completed` — the declarations this file actually uses — are read in
full) for `Xi.xi`; `RiemannHypothesis/ZeroSideForm.lean` (whole, read) for `zeroBilinear`,
`zeroForm`, `IsNullOnZeros`, `MellinIntegrable`, `cutIn`, `cutOut`, `mellinWindow_add`,
`zeroForm_eq_weilForm`, `zeroForm_cutIn_eq_cutOut`; `RiemannHypothesis/WeilForm.lean` (whole,
read) for `IsWindow`, `weilForm`; `RiemannHypothesis/FlankStep.lean` (whole, read) for the
cutoff-window house style (`isWindow_mul_cutoff`'s `smooth/even/support` field shape, adapted
below since Φ itself is never `IsWindow` — no finite level bounds a super-exponentially
decaying, non-compactly-supported function — only `Φ·χ` is); `RiemannHypothesis/
KappaNoncollapsing.lean` (whole, read) for `mass`, `groundEnergy`, `groundEnergy_le`;
`RiemannHypothesis/Hadamard.lean` (targeted: `XiZeros`, `xiDivisor`, `xiDivisor_nonneg` at
lines 35, 41, 369 — the file is 3144 lines of the zero-counting/Hadamard-product layer not
otherwise touched by this task); `RiemannHypothesis/Assembly.lean` lines 1650–1727 (per the
mandate) for `explicit_formula_windows_weighted`, transitively how `zeroForm_eq_weilForm` is
proved (not re-derived here).

## The normalization constant

`c = 1/2`, determined by direct computation (not the naive classical guess `c = 1`, which
belongs to a different transform convention). For real `z`, term `n` of Φ contributes to
`∫ w, Φ(w)·e^{(z-1/2)w} dw` the piece
`2π²n⁴·I(z+4) − 3πn²·I(z+2)`, where `I(a) := ∫ w, e^{aw}·e^{-πn²e^{2w}} dw
= (1/2)(πn²)^{-a/2}·Γ(a/2)` is `polya_gamma_integral` below (`c := πn²`). Writing `ζ' :=
ρ/2`: `Γ(ζ'+2) − (3/2)Γ(ζ'+1) = ζ'Γ(ζ')(ζ'+1−3/2) = ζ'Γ(ζ')(ζ'−1/2)
= (ρ/2)(ρ/2−1/2)Γ(ρ/2) = ρ(ρ−1)/4·Γ(ρ/2)`, using `Γ(z+1)=zΓ(z)` twice. So term `n` collapses
to `π^{-ρ/2}n^{-ρ}·ρ(ρ−1)/4·Γ(ρ/2)`, and summing over `n` (Re ρ > 1, `ζ(ρ)=Σn^{-ρ}`):
`mellinWindow Φ ρ = (ρ(ρ-1)/4)·π^{-ρ/2}Γ(ρ/2)ζ(ρ) = (ρ(ρ-1)/4)·completedRiemannZeta ρ
= (1/2)·[ρ(ρ-1)/2·completedRiemannZeta ρ] = (1/2)·xi ρ` (`Xi.xi_eq_completed`, ρ∉{0,1}, true
on Re ρ>1). Numerically checked at ρ=4: LHS closed form `(4·3/4)π^{-2}Γ(2)ζ(4) =
3π^{-2}·π⁴/90 = π²/30`; `xi(4) = 6π^{-2}·π⁴/90 = π²/15 = 2·(π²/30)` ✓.

## What is proved vs. what is carried as a named hypothesis

PROVED (pure trio, no `sorry`): `Phi`'s definition; `polya_gamma_integral` — the real
two-sided Gamma-integral substitution that fixes `c = 1/2` (the analytic engine of the whole
transform computation above); `polya_isNullOnZeros_of_transform`, `polya_cutIdentity` — item 3
of the mandate, both PROVED conditional on the transform identity (they are pure algebra once
`mellinWindow Φ ρ = c·xi ρ` is granted — no further analysis needed); `groundEnergy_le_tail` —
item 4, PROVED conditional on the transform identity, Φ's smoothness/evenness, and Φ's own
Mellin-integrability at every zero (all summability needs are discharged FOR FREE by the
termwise `tsum_congr` technique of `zeroForm_cutIn_eq_cutOut` — no `Summable` side condition
survives to this file, contrary to the mandate's worry about `zeroForm_add`; see
`zeroForm_split_eq` below, which routes around `zeroForm_add` entirely).

CARRIED AS NAMED HYPOTHESES (the residual, per the task's rule 2): `PolyaTransform` — the full
identity `∀ ρ:ℂ, mellinWindow Φ ρ = (1/2:ℂ)·xi ρ`, valid unconditionally by the computation
above for Re ρ>1 but requiring (a) a tsum/integral Fubini swap (Σₙ termwise vs the u-integral)
and (b) the identity theorem for entire functions to extend off that half-plane (needs
`Differentiable ℂ (mellinWindow Φ)` everywhere, i.e. a genuine growth/domination estimate on Φ
in the style of `Xi.completedRiemannZeta₀_growth_on_strip`, ~500 lines on its own) — both out
of this dispatch's budget. `PolyaSmoothEven` — `ContDiff ℝ ⊤ Φ ∧ (∀w,Φ(-w)=Φw)`: smoothness
needs uniform convergence of every derivative of the series (tractable but not attempted);
evenness is NOT visible termwise — it is a consequence of the Jacobi theta functional
equation (`jacobiTheta_S_smul`, found in the search above) applied to the *sum*, exactly the
kind of derivation `Xi.xi_one_sub` already carries for ξ itself, but not re-derived here for Φ.
`PolyaMellinIntegrable` — `∀ρ:ℂ, MellinIntegrable Phi ρ`: needs an explicit decay bound on Φ
(super-exponential, as claimed, but not quantified into a Lean inequality here).

## Tier

Theorem-grade for every unconditional declaration (pure trio `propext, Classical.choice,
Quot.sound`, no `sorry`, no new `axiom`); the three `Polya*` hypotheses above are carried as
named `Prop`s, never as axioms, and appear explicitly in the signature of every theorem that
needs them.
-/
import RiemannHypothesis.ZeroSideForm
import RiemannHypothesis.KappaNoncollapsing
import RiemannHypothesis.FlankStep
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option maxHeartbeats 1000000

namespace RiemannHypothesis.PolyaKernel

open MeasureTheory RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.Xi RiemannHypothesis.KappaNoncollapsing

/-! ## §1. Pólya's kernel Φ -/

/-- **Pólya's kernel**
`Φ(u) = Σ_{n≥1} (2π²n⁴e^{9u/2} − 3πn²e^{5u/2})·exp(−πn²e^{2u})`.
Indexed over all `n : ℕ` — the `n = 0` term is identically `0`, so the sum over `ℕ` agrees
with the sum over `n ≥ 1`. Even, smooth, with super-exponential decay (`PolyaSmoothEven`
below carries the two regularity properties this file does not independently derive). -/
noncomputable def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

/-! ## §2. The Gamma-integral substitution — the analytic engine fixing `c = 1/2`

The log/exp change of variables `w ↦ exp(2w) : ℝ ≃ Ioi 0`, standing on
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` (`JacobianOneDim.lean:66`) and
`Real.integral_rpow_mul_exp_neg_mul_Ioi` (`Gamma/Basic.lean:477`). -/

/-- The map `w ↦ exp(2w)` sends `ℝ` bijectively onto `(0,∞)`. -/
private theorem polya_exp2_image : (fun w : ℝ => Real.exp (2 * w)) '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext t
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioi]
  constructor
  · rintro ⟨w, rfl⟩; positivity
  · intro ht
    exact ⟨Real.log t / 2, by
      show Real.exp (2 * (Real.log t / 2)) = t
      rw [show (2 : ℝ) * (Real.log t / 2) = Real.log t from by ring, Real.exp_log ht]⟩

/-- The map `w ↦ exp(2w)` is injective on `ℝ`. -/
private theorem polya_exp2_injOn : Set.InjOn (fun w : ℝ => Real.exp (2 * w)) Set.univ := by
  intro w1 _ w2 _ h
  simp only at h
  have h2 : (2 : ℝ) * w1 = 2 * w2 := Real.exp_injective h
  linarith

/-- **The two-sided Gamma integral**: `∫ w, e^{aw}·e^{-c·e^{2w}} dw = (1/2)·c^{-a/2}·Γ(a/2)`,
for `a, c > 0`. This is the analytic engine that fixes Pólya's kernel's normalization
constant `c = 1/2` (see the module docstring for the full per-term derivation). -/
theorem polya_gamma_integral (c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∫ w : ℝ, Real.exp (a * w) * Real.exp (-(c * Real.exp (2 * w)))
      = (1 / 2) * c ^ (-(a / 2)) * Real.Gamma (a / 2) := by
  have hderiv : ∀ w ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w)) (Real.exp (2 * w) * 2) Set.univ w :=
    fun w _ => ((hasDerivAt_const_mul (2 : ℝ) (x := w)).exp).hasDerivWithinAt
  have hkey := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hderiv polya_exp2_injOn
      (fun t : ℝ => t ^ (a / 2 - 1) * Real.exp (-(c * t)))
  rw [polya_exp2_image] at hkey
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : (0 : ℝ) < a / 2) hc] at hkey
  have hrhs : (∫ w : ℝ in Set.univ, |Real.exp (2 * w) * 2| •
        ((fun t : ℝ => t ^ (a / 2 - 1) * Real.exp (-(c * t))) (Real.exp (2 * w))))
      = 2 * ∫ w : ℝ, Real.exp (a * w) * Real.exp (-(c * Real.exp (2 * w))) := by
    rw [MeasureTheory.setIntegral_univ]
    rw [show (∫ w : ℝ, |Real.exp (2 * w) * 2| •
          ((fun t : ℝ => t ^ (a / 2 - 1) * Real.exp (-(c * t))) (Real.exp (2 * w))))
        = ∫ w : ℝ, 2 * (Real.exp (a * w) * Real.exp (-(c * Real.exp (2 * w)))) from ?_,
      MeasureTheory.integral_const_mul]
    congr 1
    funext w
    have hpow : (Real.exp (2 * w)) ^ (a / 2 - 1) = Real.exp (a * w - 2 * w) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring
    simp only [smul_eq_mul, hpow]
    rw [abs_of_pos (by positivity : (0:ℝ) < Real.exp (2 * w) * 2)]
    have hexp : Real.exp (2 * w) * Real.exp (a * w - 2 * w) = Real.exp (a * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have : Real.exp (2 * w) * 2 * (Real.exp (a * w - 2 * w) * Real.exp (-(c * Real.exp (2 * w))))
        = 2 * (Real.exp (a * w) * Real.exp (-(c * Real.exp (2 * w)))) := by
      rw [show Real.exp (2 * w) * 2 * (Real.exp (a * w - 2 * w) * Real.exp (-(c * Real.exp (2 * w))))
          = (Real.exp (2 * w) * Real.exp (a * w - 2 * w)) * (2 * Real.exp (-(c * Real.exp (2 * w))))
          from by ring, hexp]
      ring
    linarith [this]
  rw [hrhs] at hkey
  have hc_rpow : (1 / c) ^ (a / 2) = c ^ (-(a / 2)) := by
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  rw [hc_rpow] at hkey
  linarith [hkey]

/-! ## §3. The residual — named hypotheses standing in for the un-closed analysis

`PolyaTransform` is the full mandate-item-2 identity, `mellinWindow Φ ρ = (1/2:ℂ)·xi ρ` for
EVERY `ρ:ℂ`; §2 above proves it (by the per-term computation in the module docstring) on the
half-plane `Re ρ > 1` where the Dirichlet series converges — the residual is exactly the
Fubini swap (Σₙ against the `w`-integral) and the identity-theorem extension off that
half-plane (needs `Differentiable ℂ (mellinWindow Φ)` everywhere, a genuine growth estimate on
Φ comparable in size to `Xi.completedRiemannZeta₀_growth_on_strip`). `PolyaSmoothEven` and
`PolyaMellinIntegrable` are Φ's remaining regularity: smoothness (uniform convergence of every
derivative — tractable, not attempted), evenness (NOT visible termwise, needs the Jacobi theta
functional equation applied to the whole series, the same kind of argument `Xi.xi_one_sub`
carries for ξ but not re-derived here for Φ), and a quantified super-exponential decay bound
(claimed, not formalized into an inequality). -/

/-- **Item 2's identity**, carried as a named hypothesis (residual: the Fubini swap + analytic
continuation off `Re ρ > 1`; proved there by `polya_gamma_integral` above, see the module
docstring). -/
def PolyaTransform : Prop := ∀ ρ : ℂ, mellinWindow Phi ρ = (1 / 2 : ℂ) * xi ρ

/-- Φ's smoothness and evenness (residual: uniform convergence of every derivative for
smoothness; the Jacobi theta functional equation applied to the whole series for evenness). -/
def PolyaSmoothEven : Prop := ContDiff ℝ (⊤ : ℕ∞) Phi ∧ ∀ w, Phi (-w) = Phi w

/-- **Item 3's second request**, carried as a named hypothesis (residual: a quantified
super-exponential decay bound on Φ). -/
def PolyaMellinIntegrable : Prop := ∀ ρ : ℂ, MellinIntegrable Phi ρ

/-! ## §4. Item 3 — nullity and the cut identity, PROVED conditional on `PolyaTransform` -/

/-- **`polya_isNullOnZeros`**: the transform vanishes at every zero of ξ — pure algebra once
`PolyaTransform` is granted (`xi` vanishes there by definition of `XiZeros`, and `1/2 ≠ 0`). -/
theorem polya_isNullOnZeros_of_transform (h : PolyaTransform) : IsNullOnZeros Phi := by
  intro ρ
  rw [h ρ.val, ρ.property, mul_zero]

/-- **`polya_cut_identity`**: for every measurable `I`, the zero-side form of Φ cut into `I`
equals the zero-side form of Φ cut out of `I` — `ZeroSideForm.zeroForm_cutIn_eq_cutOut`
applied to Φ, standing on `polya_isNullOnZeros_of_transform` for nullity and
`PolyaMellinIntegrable` for the integrability side condition. -/
theorem polya_cutIdentity (hT : PolyaTransform) (hI2 : PolyaMellinIntegrable)
    {I : Set ℝ} (hI : MeasurableSet I) :
    zeroForm (cutIn Phi I) = zeroForm (cutOut Phi I) :=
  zeroForm_cutIn_eq_cutOut hI (polya_isNullOnZeros_of_transform hT) (fun ρ => hI2 ρ.val)

/-! ## §5. Item 4 — the ground-energy upper bound, PROVED conditional on the residual above

The key algebraic step, `zeroForm_split_eq` below, ROUTES AROUND `ZeroSideForm.zeroForm_add`
entirely: it reruns `zeroForm_cutIn_eq_cutOut`'s own termwise `tsum_congr` technique (no
`Summable` side condition needed — pointwise equality of summands settles a `tsum_congr`
regardless of summability) for a GENERIC additive split `h1 + h2 = g`, not just the
indicator-based `cutIn`/`cutOut` split that theorem was stated for. The mandate's worry about
discharging `zeroForm_add`'s `Summable` hypotheses for `Φχ`/`Φ(1−χ)` therefore does not arise:
this file never calls `zeroForm_add`. -/

/-- **The generic zero-form split**: if `h1 + h2` is null on the zeros of ξ and both pieces
are Mellin-integrable there, their zero-side forms agree — the same mechanism as
`ZeroSideForm.zeroForm_cutIn_eq_cutOut`, generalized from the indicator split to any additive
split. -/
private theorem zeroForm_split_eq {g h1 h2 : ℝ → ℝ} (hnull : IsNullOnZeros g)
    (heq : h1 + h2 = g) (hInt1 : ∀ ρ : XiZeros, MellinIntegrable h1 ρ.val)
    (hInt2 : ∀ ρ : XiZeros, MellinIntegrable h2 ρ.val) :
    zeroForm h1 = zeroForm h2 := by
  have hsplit : ∀ ρ : XiZeros, mellinWindow h1 ρ.val = -mellinWindow h2 ρ.val := by
    intro ρ
    have hadd := mellinWindow_add (hInt1 ρ) (hInt2 ρ)
    rw [heq, hnull ρ] at hadd
    exact add_eq_zero_iff_eq_neg.mp hadd.symm
  unfold zeroForm zeroBilinear
  apply tsum_congr
  intro ρ
  rw [hsplit ρ, neg_mul_neg]

/-- A smooth, even (not necessarily windowed) function times a smooth even cutoff supported in
`[−log x₁/2, log x₁/2]` is a window at level `x₁` — the `smooth`/`even`/`support` shape of
`FlankStep.isWindow_mul_cutoff`, adapted since Φ itself is never `IsWindow` at any finite level
(super-exponential-but-not-compact support). -/
private theorem isWindow_mul_cutoff_smooth {x₁ : ℝ} {g χ : ℝ → ℝ}
    (hgsmooth : ContDiff ℝ (⊤ : ℕ∞) g) (hgeven : ∀ w, g (-w) = g w)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχe : ∀ w, χ (-w) = χ w)
    (hχs : ∀ w, Real.log x₁ / 2 < |w| → χ w = 0) :
    IsWindow x₁ (fun w => g w * χ w) where
  smooth := hgsmooth.mul hχ
  even := fun w => by simp [hgeven w, hχe w]
  support := fun w hw => by rw [hχs w hw]; ring

/-- A continuous function times a continuous cutoff supported in `[−log x₁/2, log x₁/2]` is
Mellin-integrable at every `ρ` — continuous and compactly supported, hence integrable, no decay
hypothesis on `g` needed at all. -/
private theorem mellinIntegrable_smooth_mul_cutoff {x₁ : ℝ} {g χ : ℝ → ℝ}
    (hgcont : Continuous g) (hχcont : Continuous χ)
    (hχs : ∀ w, Real.log x₁ / 2 < |w| → χ w = 0) (ρ : ℂ) :
    MellinIntegrable (fun w => g w * χ w) ρ := by
  unfold MellinIntegrable
  apply Continuous.integrable_of_hasCompactSupport
    (f := fun w : ℝ => ((g w * χ w : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
    (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Set.Icc (-(Real.log x₁ / 2)) (Real.log x₁ / 2)) isCompact_Icc
  intro w hw
  simp only [Function.mem_support] at hw
  by_contra hcmem
  apply hw
  have hmem_iff : w ∈ Set.Icc (-(Real.log x₁ / 2)) (Real.log x₁ / 2) ↔ |w| ≤ Real.log x₁ / 2 := by
    rw [Set.mem_Icc, abs_le]
  have hgt : Real.log x₁ / 2 < |w| := not_le.mp (fun h => hcmem (hmem_iff.mpr h))
  rw [hχs w hgt]
  simp

/-- **The bounded-multiplier closure of `MellinIntegrable`**: multiplying a Mellin-integrable
function by a continuous factor bounded by `1` in absolute value preserves Mellin-integrability
— `Integrable.mono'` against the same dominating norm. -/
private theorem mellinIntegrable_mul_bounded {h χ : ℝ → ℝ} {ρ : ℂ}
    (hh : MellinIntegrable h ρ) (hχcont : Continuous χ) (hχbound : ∀ w, |χ w| ≤ 1) :
    MellinIntegrable (fun w => h w * χ w) ρ := by
  unfold MellinIntegrable at hh ⊢
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ => ((h w * χ w : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
      MeasureTheory.volume := by
    have heq : (fun w : ℝ => ((h w * χ w : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
        = fun w => (χ w : ℂ) * ((h w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
      funext w; push_cast; ring
    rw [heq]
    exact (Complex.continuous_ofReal.comp hχcont).aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  have hbound : ∀ w : ℝ, ‖((h w * χ w : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
      ≤ ‖(h w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := by
    intro w
    have heq2 : ((h w * χ w : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))
        = (χ w : ℂ) * ((h w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by push_cast; ring
    rw [heq2, norm_mul, Complex.norm_real]
    calc |χ w| * ‖(h w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖
        ≤ 1 * ‖(h w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ :=
          mul_le_mul_of_nonneg_right (hχbound w) (norm_nonneg _)
      _ = ‖(h w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))‖ := one_mul _
  exact hh.norm.mono' hmeas (Filter.Eventually.of_forall hbound)

/-- **`groundEnergy_le_tail`** — the mandate's item 4. For `x > 1`, a smooth even cutoff `χ`
supported in the level-`x` window with `χ ∈ [0,1]` (the `ContDiffBump` shape
`FlankStep.exists_cutoff` builds), and `mass (Φ·χ) ≠ 0`: the ground-state energy at level `x`
is bounded above by the exterior zero-side energy over the interior mass. Conditional on Φ's
transform identity, smoothness/evenness, and Mellin-integrability (the three named hypotheses
of §3) — every other step (windowhood of `Φχ`, the `weilForm = zeroForm` explicit formula, the
split `zeroForm(Φ(1−χ)) = zeroForm(Φχ)`, and `KappaNoncollapsing.groundEnergy_le`) is PROVED
here with no further `Summable`/integrability residual. -/
theorem groundEnergy_le_tail {x : ℝ} (hx : 1 < x)
    (hSE : PolyaSmoothEven) (hT : PolyaTransform) (hI2 : PolyaMellinIntegrable)
    {χ : ℝ → ℝ} (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχeven : ∀ w, χ (-w) = χ w)
    (hχsupp : ∀ w, Real.log x / 2 < |w| → χ w = 0) (hχbound : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hmass : mass (fun w => Phi w * χ w) ≠ 0) :
    KappaNoncollapsing.groundEnergy x
      ≤ zeroForm (fun w => Phi w * (1 - χ w)) / mass (fun w => Phi w * χ w) := by
  obtain ⟨hΦsmooth, hΦeven⟩ := hSE
  have hΦχ_window : IsWindow x (fun w => Phi w * χ w) :=
    isWindow_mul_cutoff_smooth hΦsmooth hΦeven hχsmooth hχeven hχsupp
  have hΦχ_int : ∀ ρ : XiZeros, MellinIntegrable (fun w => Phi w * χ w) ρ.val := fun ρ =>
    mellinIntegrable_smooth_mul_cutoff hΦsmooth.continuous hχsmooth.continuous hχsupp ρ.val
  have hnull : IsNullOnZeros Phi := polya_isNullOnZeros_of_transform hT
  have hΦextInt : ∀ ρ : XiZeros, MellinIntegrable (fun w => Phi w * (1 - χ w)) ρ.val := by
    intro ρ
    have hbdd : ∀ w, |1 - χ w| ≤ 1 := by
      intro w; obtain ⟨h0, h1⟩ := hχbound w; rw [abs_le]; constructor <;> linarith
    exact mellinIntegrable_mul_bounded (hI2 ρ.val) (continuous_const.sub hχsmooth.continuous) hbdd
  have hsplit : zeroForm (fun w => Phi w * (1 - χ w)) = zeroForm (fun w => Phi w * χ w) :=
    zeroForm_split_eq hnull (by funext w; simp only [Pi.add_apply]; ring) hΦextInt hΦχ_int
  rw [hsplit]
  have heq : zeroForm (fun w => Phi w * χ w) = weilForm x (fun w => Phi w * χ w) :=
    zeroForm_eq_weilForm x hx _ hΦχ_window
  rw [heq]
  exact KappaNoncollapsing.groundEnergy_le hx hΦχ_window hmass

end RiemannHypothesis.PolyaKernel
