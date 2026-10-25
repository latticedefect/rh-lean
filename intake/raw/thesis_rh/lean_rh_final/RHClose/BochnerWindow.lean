/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import PrimeNumberTheoremAnd.Wiener
import RiemannHypothesis.WeilForm
import RHClose.CosTransformBridge

/-!
# `RHClose.BochnerWindow` — a window with a PROVED sign pair (`g ≥ 0`, `ĝ ≥ 0`)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Shown search.** `grep -rln "Bochner\|PositiveDefinite\|Fejer\|Fejér"` over `SpherePacking/`,
`RiemannHypothesis/`, `PrimeNumberTheoremAnd/`, `ClassicalRH/` hits
`PrimeNumberTheoremAnd/Unused/Fejer_I_know_this_is_dirty_but_it_typechecks.lean` — a *discrete*
Fejér-kernel / Hardy Tauberian development for periodic Fourier **series** (`ℕ`-indexed Cesàro
means), not the continuous self-convolution mechanism this file needs; it does not reduce this
work. The mechanism that *does* reduce this work is already vendored, under its own name, at
`PrimeNumberTheoremAnd/Wiener.lean:3571`
(`auto_cheby_exists_smooth_nonneg_fourier_kernel`, read in full 2026-09-04): a smooth compactly
supported `ψ = φ ⋆ φ_rev` (`φ_rev x = conj (φ (-x))`) with `∀ y, 0 ≤ (𝓕 ψ y).re ∧ (𝓕 ψ y).im = 0`,
via `𝓕(φ ⋆ φ_rev) = 𝓕φ · conj(𝓕φ) = |𝓕φ|²` (`Real.fourierIntegral_convolution` :3525,
`Real.fourierIntegral_conj_neg` :3554, `Complex.normSq_eq_conj_mul_self`). That lemma's own bump
`φ_real` (`smooth_urysohn_support_Ioo`, `SmoothExistence.lean:13`) is instantiated
`a=1/2,b=1,c=1,d=2`, entirely on the positive axis — not symmetric, so its `ψ` is not even and
cannot be used as a window as-is. This file re-runs the *same* construction with a symmetric
bump (`a=-1,b=-1/2,c=1/2,d=1`) and, crucially, exposes the bump `bochnerBump` and its
autocorrelation, which `auto_cheby_exists_smooth_nonneg_fourier_kernel`'s existential packaging
does not (that theorem only exports facts about `𝓕 ψ`, never about `ψ` itself, so it cannot supply
the pointwise sign of `g` that this file also needs).

**The `𝓕` ↔ `cosTransform` bridge is already public in this corpus.** `RiemannHypothesis/Collapse.lean`
proves `fourier_GC_eq_cosTransform` but marks it `private` (file-scoped); rather than re-deriving it a
second time, this file stands on `RHClose/CosTransformBridge.lean`, which already re-exposes the *same*
proof under public names (`RHClose.CosTransformBridge.GC`,
`RHClose.CosTransformBridge.cosTransform_nonneg_of_fourier_nonneg`) precisely so that a transform-side
sign result can cross the bridge without a third copy of the argument. That is the file this work
stands on for the bridge; `PrimeNumberTheoremAnd/Wiener.lean` is the file this work stands on for the
Bochner/self-convolution mechanism; `RiemannHypothesis/WeilForm.lean` supplies `IsWindow`, `cosTransform`,
`autocorr`, `autocorr_neg` (the general evenness of *any* autocorrelation, needed below with no extra
work).

## What this file proves

`bochnerWindow : ℝ → ℝ := autocorr bochnerBump`, the autocorrelation of a nonnegative smooth
compactly-supported bump. It is:

* `bochnerWindow_nonneg` — `0 ≤ bochnerWindow w` for every `w` (autocorrelation of a nonnegative
  function is nonnegative pointwise — the two integrand factors are each `≥ 0`);
* `bochnerWindow_even` — `bochnerWindow (-w) = bochnerWindow w` (`autocorr_neg`, unconditional);
* `bochnerWindow_cosTransform_nonneg` — `0 ≤ cosTransform bochnerWindow τ` for **every** `τ`, not
  merely `cosTransform bochnerWindow τ ^ 2 ≥ 0`. This is the substantive half: the
  autocorrelation of `bochnerBump` is (up to the real/complex, `GC`/`cosTransform`, `2π`
  bookkeeping) exactly the Wiener self-convolution `φ ⋆ φ_rev`, whose Fourier transform is
  `|𝓕φ|² ≥ 0`;
* `isWindow_bochnerWindow` — `IsWindow (Real.exp 4) bochnerWindow`: smooth, even, and supported in
  `[-2, 2] ⊆ [-(log(e⁴))/2, (log(e⁴))/2] = [-2, 2]`.

## Scope note (honest)

This is a **sign-controlled test function**, the one-dimensional analogue of the magic-function
sign pair `f ≤ 0` outside a shell / `𝓕 f ≥ 0` everywhere from Viazovska's sphere-packing proof
(`SpherePacking/CohnElkies/LPBound.lean` is the structurally parallel Cohn–Elkies statement in that
corpus — flagged in `WeilForm.lean`'s own docstring as "not substitutable", since the LP bound there
packages a *linear-programming* certificate, not a bare sign pair). **This file is not, by itself, a
proof of anything about `StabilityHypothesis` or RH.** `bochnerWindow` is not shown to make
`weilForm` nonnegative (that needs control of `poleMoment`, `archKernel`, and the prime comb as
well — untouched here); it only exhibits, for the first time in this tree, one concrete window
carrying a *proved* sign on both sides of the cosine transform.
-/

namespace RiemannHypothesis

open MeasureTheory Complex
open scoped FourierTransform ComplexConjugate ContDiff RealInnerProductSpace

/-! ## The bump -/

private lemma bochnerBump_exists :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ (⊤ : ℕ∞) Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc (-(1 : ℝ) / 2) (1 / 2)) 1 ≤ Ψ ∧
    Ψ ≤ Set.indicator (Set.Ioo (-(1 : ℝ)) 1) 1 ∧
    (Function.support Ψ = Set.Ioo (-(1 : ℝ)) 1) :=
  smooth_urysohn_support_Ioo (a := -1) (b := -1 / 2) (c := 1 / 2) (d := 1) (by norm_num)
    (by norm_num)

/-- A smooth, nonnegative, compactly supported bump, symmetric bounds `(-1, 1)`, from the
vendored Urysohn construction (`PrimeNumberTheoremAnd/SmoothExistence.lean:13`). -/
noncomputable def bochnerBump : ℝ → ℝ := bochnerBump_exists.choose

lemma bochnerBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) bochnerBump :=
  bochnerBump_exists.choose_spec.1

lemma bochnerBump_compactSupport : HasCompactSupport bochnerBump :=
  bochnerBump_exists.choose_spec.2.1

private lemma bochnerBump_lower :
    Set.indicator (Set.Icc (-(1 : ℝ) / 2) (1 / 2)) 1 ≤ bochnerBump :=
  bochnerBump_exists.choose_spec.2.2.1

private lemma bochnerBump_upper :
    bochnerBump ≤ Set.indicator (Set.Ioo (-(1 : ℝ)) 1) 1 :=
  bochnerBump_exists.choose_spec.2.2.2.1

lemma bochnerBump_support : Function.support bochnerBump = Set.Ioo (-(1 : ℝ)) 1 :=
  bochnerBump_exists.choose_spec.2.2.2.2

lemma bochnerBump_nonneg (w : ℝ) : 0 ≤ bochnerBump w := by
  have h := bochnerBump_lower w
  by_cases hw : w ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2)
  · simp only [Set.indicator_of_mem hw, Pi.one_apply] at h; linarith
  · simp only [Set.indicator_of_notMem hw] at h; exact h

/-! ## The window: the autocorrelation of the bump -/

/-- **The construction.** The self-correlation (= self-convolution, since `autocorr` is
translation-symmetric regardless of the parity of `bochnerBump`) of a nonnegative smooth
compactly supported bump. -/
noncomputable def bochnerWindow : ℝ → ℝ := autocorr bochnerBump

lemma bochnerWindow_nonneg (w : ℝ) : 0 ≤ bochnerWindow w := by
  unfold bochnerWindow autocorr
  apply MeasureTheory.integral_nonneg
  intro y
  exact mul_nonneg (bochnerBump_nonneg y) (bochnerBump_nonneg (y + w))

lemma bochnerWindow_even (w : ℝ) : bochnerWindow (-w) = bochnerWindow w :=
  autocorr_neg bochnerBump w

/-- The reversed bump `x ↦ bochnerBump (-x)`, smooth and compactly supported. -/
private noncomputable def bochnerBumpRev : ℝ → ℝ := fun x => bochnerBump (-x)

private lemma bochnerBumpRev_contDiff : ContDiff ℝ (⊤ : ℕ∞) bochnerBumpRev :=
  bochnerBump_contDiff.comp contDiff_neg

private lemma bochnerBumpRev_compactSupport : HasCompactSupport bochnerBumpRev :=
  bochnerBump_compactSupport.comp_homeomorph (Homeomorph.neg ℝ)

/-- `bochnerWindow` is the (real) self-convolution `bochnerBump ⋆ bochnerBumpRev`. -/
private lemma bochnerWindow_eq_convolution (t : ℝ) :
    MeasureTheory.convolution bochnerBump bochnerBumpRev (ContinuousLinearMap.mul ℝ ℝ)
      volume t = bochnerWindow t := by
  rw [MeasureTheory.convolution_def]
  have hpt : ∀ w : ℝ,
      (ContinuousLinearMap.mul ℝ ℝ (bochnerBump w)) (bochnerBumpRev (t - w))
        = bochnerBump w * bochnerBump (w + (-t)) := by
    intro w
    show bochnerBump w * bochnerBump (-(t - w)) = bochnerBump w * bochnerBump (w + (-t))
    congr 2
    ring
  simp_rw [hpt]
  exact bochnerWindow_even t

private lemma bochnerWindow_eq_convolution' :
    MeasureTheory.convolution bochnerBump bochnerBumpRev (ContinuousLinearMap.mul ℝ ℝ) volume
      = bochnerWindow :=
  funext bochnerWindow_eq_convolution

private lemma bochnerWindow_contDiff : ContDiff ℝ (⊤ : ℕ∞) bochnerWindow := by
  rw [← bochnerWindow_eq_convolution']
  exact bochnerBumpRev_compactSupport.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) bochnerBump_contDiff.continuous.locallyIntegrable
    bochnerBumpRev_contDiff

private lemma bochnerWindow_hasCompactSupport : HasCompactSupport bochnerWindow := by
  rw [← bochnerWindow_eq_convolution']
  exact HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    bochnerBump_compactSupport bochnerBumpRev_compactSupport

lemma isWindow_bochnerWindow : IsWindow (Real.exp 4) bochnerWindow := by
  refine ⟨bochnerWindow_contDiff, bochnerWindow_even, ?_⟩
  intro w hw
  rw [Real.log_exp] at hw
  norm_num at hw
  have hcase : (2 : ℝ) < w ∨ w < -2 := by
    rcases lt_abs.mp hw with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  show bochnerWindow w = 0
  unfold bochnerWindow autocorr
  have hzero : (fun y : ℝ => bochnerBump y * bochnerBump (y + w)) = fun _ => (0 : ℝ) := by
    funext y
    by_cases hy : bochnerBump y = 0
    · simp [hy]
    · have hyin : y ∈ Set.Ioo (-(1 : ℝ)) 1 := by
        rw [← bochnerBump_support]; exact Function.mem_support.mpr hy
      have hout : y + w ∉ Set.Ioo (-(1 : ℝ)) 1 := by
        intro hmem
        rcases hcase with h | h
        · linarith [hmem.2, hyin.1]
        · linarith [hmem.1, hyin.2]
      have hz : bochnerBump (y + w) = 0 := by
        by_contra hcontra
        exact hout (by rw [← bochnerBump_support]; exact Function.mem_support.mpr hcontra)
      simp [hz]
  rw [hzero]
  simp

/-! ## The transform-side sign: `𝓕(φ ⋆ φ_rev) = |𝓕φ|² ≥ 0`

Transcribed from `PrimeNumberTheoremAnd/Wiener.lean:3571`
(`auto_cheby_exists_smooth_nonneg_fourier_kernel`) with `bochnerBump` in place of that lemma's own
(non-symmetric) `φ_real`, so that the same mechanism can be *exposed* rather than only asserted
existentially. -/

/-- The complexification of `bochnerBump`. -/
private noncomputable def bochnerPhi : ℝ → ℂ := Complex.ofReal ∘ bochnerBump

/-- `φ_rev x = conj (φ (-x))` — the exact shape used by
`Real.fourierIntegral_conj_neg` (`PrimeNumberTheoremAnd/Wiener.lean:3554`). -/
private noncomputable def bochnerPhiRev : ℝ → ℂ := fun x => conj (bochnerPhi (-x))

private noncomputable def bochnerPsi : ℝ → ℂ :=
  MeasureTheory.convolution bochnerPhi bochnerPhiRev (ContinuousLinearMap.mul ℂ ℂ) volume

private lemma bochnerPhi_contDiff : ContDiff ℝ (⊤ : ℕ∞) bochnerPhi :=
  contDiff_ofReal.comp bochnerBump_contDiff

private lemma bochnerPhi_compactSupport : HasCompactSupport bochnerPhi :=
  bochnerBump_compactSupport.comp_left rfl

private lemma bochnerPhiRev_contDiff : ContDiff ℝ (⊤ : ℕ∞) bochnerPhiRev :=
  Complex.conjCLE.contDiff.comp (bochnerPhi_contDiff.comp contDiff_neg)

private lemma bochnerPhiRev_compactSupport : HasCompactSupport bochnerPhiRev :=
  (bochnerPhi_compactSupport.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (by simp)

private lemma bochnerPhi_integrable : Integrable bochnerPhi :=
  bochnerPhi_contDiff.continuous.integrable_of_hasCompactSupport bochnerPhi_compactSupport

private lemma bochnerPhiRev_integrable : Integrable bochnerPhiRev :=
  bochnerPhiRev_contDiff.continuous.integrable_of_hasCompactSupport bochnerPhiRev_compactSupport

/-- **The Bochner step, verbatim from Wiener.lean's proof**: `𝓕(φ ⋆ φ_rev) = 𝓕φ · conj(𝓕φ)`, whose
real part is `Complex.normSq (𝓕φ ·) ≥ 0` and whose imaginary part is `0`. -/
private lemma bochnerPsi_fourier_nonneg (y : ℝ) :
    0 ≤ (𝓕 bochnerPsi y).re ∧ (𝓕 bochnerPsi y).im = 0 := by
  rw [bochnerPsi, Real.fourierIntegral_convolution bochnerPhi_integrable bochnerPhiRev_integrable,
    Pi.mul_apply, show bochnerPhiRev = (fun x => conj (bochnerPhi (-x))) from rfl,
    Real.fourierIntegral_conj_neg y, mul_comm, ← Complex.normSq_eq_conj_mul_self]
  exact ⟨Complex.normSq_nonneg _, rfl⟩

/-- **The real bridge**: `bochnerPsi` (Wiener's complex self-convolution) is literally the
complexification of `bochnerWindow` (this project's real autocorrelation) — the same object, seen
through two different pieces of vendored machinery. -/
private lemma bochnerPsi_eq_window (t : ℝ) : bochnerPsi t = ((bochnerWindow t : ℝ) : ℂ) := by
  rw [bochnerPsi, MeasureTheory.convolution_def]
  have hpt : ∀ w : ℝ,
      (ContinuousLinearMap.mul ℂ ℂ (bochnerPhi w)) (bochnerPhiRev (t - w))
        = ((bochnerBump w * bochnerBump (w + (-t)) : ℝ) : ℂ) := by
    intro w
    simp only [ContinuousLinearMap.mul_apply', bochnerPhi, bochnerPhiRev, Function.comp_apply]
    rw [show -(t - w) = w + (-t) by ring, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_complex_ofReal]
  congr 1
  show bochnerWindow (-t) = bochnerWindow t
  exact bochnerWindow_even t

private lemma bochnerWindow_GC_eq_psi :
    RHClose.CosTransformBridge.GC bochnerWindow = bochnerPsi := by
  funext t
  exact (bochnerPsi_eq_window t).symm

lemma bochnerWindow_cosTransform_nonneg (τ : ℝ) : 0 ≤ cosTransform bochnerWindow τ := by
  refine RHClose.CosTransformBridge.cosTransform_nonneg_of_fourier_nonneg
    (Real.one_lt_exp_iff.mpr (by norm_num)) isWindow_bochnerWindow (fun ξ => ?_) τ
  rw [bochnerWindow_GC_eq_psi]
  exact (bochnerPsi_fourier_nonneg ξ).1

end RiemannHypothesis
