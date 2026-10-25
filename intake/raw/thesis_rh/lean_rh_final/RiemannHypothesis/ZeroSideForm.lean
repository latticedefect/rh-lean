/-
# ZeroSideForm — the Weil form on the zero side, as the primary object

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "zeroBilinear\|zeroForm\b\|IsNullOnZeros\|
MellinIntegrable\|cutIn\b\|cutOut\b\|mellinWindow_reflect\|mellinWindow_critical_of_even\|
zeroForm_nonneg\|zeroBilinear_term_reflect\|zeroForm_eq_weilForm\|zeroBilinear_comm\|
mellinWindow_add\|mellinWindow_neg\|mellinWindow_smul\|zeroBilinear_add_left\|zeroForm_add\|
zeroBilinear_eq_zero_of_null\|zeroForm_term_nonneg_of_rh\|zeroForm_cutIn_eq_cutOut"
RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd SpherePacking` — **one hit, not zero**:
`RiemannHypothesis/ExplicitFormula.lean:141` already proves
`mellinWindow_reflect (g : ℝ → ℝ) (heven : ∀ w, g (-w) = g w) (ρ : ℂ) :
mellinWindow g (1 - ρ) = mellinWindow g ρ` — exactly item 7's involution, word for word what
this file would otherwise rebuild. **This file stands on that proof and does NOT redeclare
it** (it is transitively imported through `Assembly → ExplicitFormula` and used unqualified
below, both files sharing the `RiemannHypothesis` namespace). Every other searched name is a
genuine absence (confirmed by the same grep, no further hits) — `zeroBilinear`, `zeroForm`,
`IsNullOnZeros`, `MellinIntegrable`, `cutIn`, `cutOut` and the rest of the theorem names below
are new.

This file stands on `RiemannHypothesis/ExplicitFormulaWindows.lean` (whole, read) for
`mellinWindow` (its definition, line 348: the Mellin root `∫ w, g(w)·e^{(ρ-½)w}`),
`zeroTransform_sq` (line 547: `zeroTransform g ρ = mellinWindow g ρ ^ 2`), and
`mellinWindow_critical` (line 585, the window-hypothesis critical-line specialization whose
proof shape — `Complex.exp_mul_I` split into cos/sin parts, sine killed by evenness via
`MeasureTheory.integral_neg_eq_self` — is copied below in `mellinWindow_critical_of_even`
with `MellinIntegrable` replacing the `IsWindow`-derived compact-support integrability); on
`RiemannHypothesis/Assembly.lean` lines 1700–1727 (only, per the mandate) for
`explicit_formula_windows_weighted` — the proved value identity `weilForm x g = ∑' ρ,
xiDivisor ρ · (zeroTransform g ρ).re`, item 1's anchor; on `RiemannHypothesis/Hadamard.lean`
lines 1–80 (`xiDivisor`, `XiZeros`) plus `xiDivisor_nonneg` (line 369, found by grep — ξ is
analytic, so its divisor is nonnegative everywhere); on `RiemannHypothesis/Xi.lean` for `xi`,
`xi_zero_iff`; on `RiemannHypothesis/Zeros.lean` for `IsNontrivialZero`, `RiemannHypothesis`
(the target Prop); on `RiemannHypothesis/WeilForm.lean` for `IsWindow`, `weilForm`; on
`RiemannHypothesis/LevyBilinear.lean` (whole, read) for the house polarization style —
`levyTerm_polar`/`levyEnergy_polar`'s pattern (a pointwise termwise identity, `tsum_congr`,
then `Summable.tsum_add`/`tsum_mul_left` to split/scale the sum) is transcribed below for
`zeroForm_add`; on `RiemannHypothesis/FlankStep.lean` (whole, read) for the cutoff-window
house style (`isWindow_mul_cutoff`) — this file's cut identity instead follows the task's own
`Set.indicator`-based `cutIn`/`cutOut` shape, verified against Mathlib's `Set.indicator_self_
add_compl` (`Mathlib/Algebra/Group/Indicator.lean`, `mulIndicator_self_mul_compl` to-additive)
and `Integrable.indicator` (`Mathlib/MeasureTheory/Integral/IntegrableOn.lean:319`).

## What is proved

The Weil form on the zero side, as the primary object. Defined for any real function whose
Mellin transform exists at the zeros — no support hypothesis, no smoothness. On windows it
equals `weilForm` by the proved explicit formula. 2026-09-02.

* `zeroBilinear`, `zeroForm`, `IsNullOnZeros`, `MellinIntegrable` — the definitions.
* `zeroForm_eq_weilForm` — on windows, `zeroForm` IS `weilForm` (the explicit formula,
  termwise via `zeroTransform_sq`).
* `zeroBilinear_comm` — symmetry.
* `mellinWindow_add`, `mellinWindow_neg`, `mellinWindow_smul` — linearity of the Mellin root
  under the stated integrability.
* `zeroBilinear_add_left`, `zeroForm_add` — the polarization identity.
* `zeroBilinear_eq_zero_of_null` — a null function pairs to zero against anything.
* `cutIn`, `cutOut`, `zeroForm_cutIn_eq_cutOut` — the cut identity: a null function's zero
  form is unchanged by any measurable cut.
* `mellinWindow_reflect` (reused, not redeclared — see the search run), `zeroBilinear_term_
  reflect` — the involution, termwise.
* `mellinWindow_critical_of_even`, `zeroForm_term_nonneg_of_rh`, `zeroForm_nonneg_of_rh` — on
  the critical line the Mellin root is real, so under RH every term (and hence the whole
  form) is nonnegative.
-/
import RiemannHypothesis.Assembly

set_option maxHeartbeats 400000

namespace RiemannHypothesis

open MeasureTheory
open RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.Xi

/-! ## The definitions -/

/-- The bilinear zero-side form: the `xiDivisor`-weighted pairing of two Mellin roots across
all zeros of ξ. -/
noncomputable def zeroBilinear (g₁ g₂ : ℝ → ℝ) : ℝ :=
  ∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re

/-- The zero-side form: the diagonal of `zeroBilinear`. -/
noncomputable def zeroForm (g : ℝ → ℝ) : ℝ := zeroBilinear g g

/-- `g` is null on the zeros: its Mellin transform vanishes at every zero of ξ. -/
def IsNullOnZeros (g : ℝ → ℝ) : Prop := ∀ ρ : XiZeros, mellinWindow g ρ.val = 0

/-- The integrability needed for the Mellin transform at `ρ` — exactly the integrand of
`mellinWindow g ρ`. -/
def MellinIntegrable (g : ℝ → ℝ) (ρ : ℂ) : Prop :=
  Integrable (fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))

/-! ## (1) On windows, `zeroForm` IS `weilForm` -/

/-- **The explicit formula, read as `zeroForm = weilForm`.** Termwise via `zeroTransform_sq`
(the zero transform is the square of the Mellin root) applied to `Assembly.explicit_formula_
windows_weighted`. -/
theorem zeroForm_eq_weilForm (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    zeroForm g = weilForm x g := by
  obtain ⟨_, heq⟩ := Assembly.explicit_formula_windows_weighted x hx g hg
  rw [heq]
  unfold zeroForm zeroBilinear
  apply tsum_congr
  intro ρ
  rw [zeroTransform_sq x g hg ρ.val, pow_two]

/-! ## (2) Symmetry -/

theorem zeroBilinear_comm (g₁ g₂ : ℝ → ℝ) : zeroBilinear g₁ g₂ = zeroBilinear g₂ g₁ := by
  unfold zeroBilinear
  apply tsum_congr
  intro ρ
  rw [mul_comm (mellinWindow g₁ ρ.val) (mellinWindow g₂ ρ.val)]

/-! ## (3) Linearity of the Mellin root -/

theorem mellinWindow_add {g₁ g₂ : ℝ → ℝ} {ρ : ℂ} (hg₁ : MellinIntegrable g₁ ρ)
    (hg₂ : MellinIntegrable g₂ ρ) :
    mellinWindow (g₁ + g₂) ρ = mellinWindow g₁ ρ + mellinWindow g₂ ρ := by
  unfold mellinWindow
  unfold MellinIntegrable at hg₁ hg₂
  rw [← MeasureTheory.integral_add hg₁ hg₂]
  congr 1
  funext w
  simp only [Pi.add_apply]
  push_cast
  ring

theorem mellinWindow_neg (g : ℝ → ℝ) (ρ : ℂ) : mellinWindow (-g) ρ = -mellinWindow g ρ := by
  unfold mellinWindow
  rw [← MeasureTheory.integral_neg]
  congr 1
  funext w
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem mellinWindow_smul (c : ℝ) (g : ℝ → ℝ) (ρ : ℂ) :
    mellinWindow (fun w => c * g w) ρ = (c : ℂ) * mellinWindow g ρ := by
  unfold mellinWindow
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext w
  push_cast
  ring

/-! ## (4) Polarization -/

/-- **Additivity of `zeroBilinear` in the left slot.** -/
theorem zeroBilinear_add_left {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ∀ ρ : XiZeros, MellinIntegrable g₁ ρ.val)
    (hg₂ : ∀ ρ : XiZeros, MellinIntegrable g₂ ρ.val)
    (hS₁ : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₃ ρ.val).re))
    (hS₂ : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₂ ρ.val * mellinWindow g₃ ρ.val).re)) :
    zeroBilinear (g₁ + g₂) g₃ = zeroBilinear g₁ g₃ + zeroBilinear g₂ g₃ := by
  unfold zeroBilinear
  rw [← hS₁.tsum_add hS₂]
  apply tsum_congr
  intro ρ
  rw [mellinWindow_add (hg₁ ρ) (hg₂ ρ), add_mul, Complex.add_re]
  ring

/-- **The polarization identity.** `zeroForm` splits along a sum exactly as a quadratic form:
`zeroForm (g₁ + g₂) = zeroForm g₁ + 2·zeroBilinear g₁ g₂ + zeroForm g₂`, given the pointwise
integrability of both legs at every zero and summability of the three termwise families
(the diagonal terms and the cross term). -/
theorem zeroForm_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ ρ : XiZeros, MellinIntegrable g₁ ρ.val)
    (hg₂ : ∀ ρ : XiZeros, MellinIntegrable g₂ ρ.val)
    (hS₁ : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₁ ρ.val).re))
    (hS₂ : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₂ ρ.val * mellinWindow g₂ ρ.val).re))
    (hSB : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re)) :
    zeroForm (g₁ + g₂) = zeroForm g₁ + 2 * zeroBilinear g₁ g₂ + zeroForm g₂ := by
  have hSB' : Summable (fun ρ : XiZeros =>
      2 * ((xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re)) :=
    hSB.mul_left 2
  have hS12 : Summable (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₁ ρ.val).re
        + 2 * ((xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re)) :=
    hS₁.add hSB'
  have hpt : ∀ ρ : XiZeros, (xiDivisor ρ.val : ℝ) *
      (mellinWindow (g₁ + g₂) ρ.val * mellinWindow (g₁ + g₂) ρ.val).re
      = (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₁ ρ.val).re
        + 2 * ((xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re)
        + (xiDivisor ρ.val : ℝ) * (mellinWindow g₂ ρ.val * mellinWindow g₂ ρ.val).re := by
    intro ρ
    rw [mellinWindow_add (hg₁ ρ) (hg₂ ρ)]
    have hexp : (mellinWindow g₁ ρ.val + mellinWindow g₂ ρ.val) *
        (mellinWindow g₁ ρ.val + mellinWindow g₂ ρ.val)
        = mellinWindow g₁ ρ.val * mellinWindow g₁ ρ.val
          + mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val
          + mellinWindow g₂ ρ.val * mellinWindow g₁ ρ.val
          + mellinWindow g₂ ρ.val * mellinWindow g₂ ρ.val := by ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re,
      mul_comm (mellinWindow g₂ ρ.val) (mellinWindow g₁ ρ.val)]
    ring
  unfold zeroForm zeroBilinear
  rw [tsum_congr hpt, hS12.tsum_add hS₂, hS₁.tsum_add hSB', tsum_mul_left]

/-! ## (5) A null function pairs to zero -/

theorem zeroBilinear_eq_zero_of_null {g₁ : ℝ → ℝ} (h : IsNullOnZeros g₁) (g₂ : ℝ → ℝ) :
    zeroBilinear g₁ g₂ = 0 := by
  unfold zeroBilinear
  have hz : (fun ρ : XiZeros =>
      (xiDivisor ρ.val : ℝ) * (mellinWindow g₁ ρ.val * mellinWindow g₂ ρ.val).re)
      = fun _ => (0 : ℝ) := by
    funext ρ
    rw [h ρ]
    simp
  rw [hz, tsum_zero]

/-! ## (6) The cut identity -/

/-- The cut of `g` to `I`. -/
noncomputable def cutIn (g : ℝ → ℝ) (I : Set ℝ) : ℝ → ℝ := fun w => I.indicator g w

/-- The complementary cut of `g`, off `I`. -/
noncomputable def cutOut (g : ℝ → ℝ) (I : Set ℝ) : ℝ → ℝ := fun w => Iᶜ.indicator g w

/-- The real indicator commutes with the `ℝ → ℂ` cast. -/
private theorem indicator_ofReal (S : Set ℝ) (g : ℝ → ℝ) (w : ℝ) :
    ((S.indicator g w : ℝ) : ℂ) = S.indicator (fun w => (g w : ℂ)) w := by
  by_cases hw : w ∈ S
  · simp [Set.indicator_of_mem hw]
  · simp [Set.indicator_of_notMem hw]

/-- A cut of a Mellin-integrable function is Mellin-integrable, at any measurable set. -/
private theorem mellinIntegrable_cut {g : ℝ → ℝ} {ρ : ℂ} (hg : MellinIntegrable g ρ)
    {S : Set ℝ} (hS : MeasurableSet S) : MellinIntegrable (fun w => S.indicator g w) ρ := by
  unfold MellinIntegrable at hg ⊢
  have hpt : (fun w : ℝ => ((S.indicator g w : ℝ) : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ)))
      = S.indicator (fun w : ℝ => (g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))) := by
    funext w
    rw [indicator_ofReal S g w, Set.indicator_mul_left]
  rw [hpt]
  exact hg.indicator hS

/-- **The cut identity.** If `g` is null on the zeros and Mellin-integrable at every zero,
its zero form is unchanged by any measurable cut: the two halves carry opposite Mellin roots
at every zero (their sum is `g`'s, which vanishes), so their squares — and hence their
`zeroForm`s — agree. -/
theorem zeroForm_cutIn_eq_cutOut {g : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    (h : IsNullOnZeros g) (hg : ∀ ρ : XiZeros, MellinIntegrable g ρ.val) :
    zeroForm (cutIn g I) = zeroForm (cutOut g I) := by
  have hIntIn : ∀ ρ : XiZeros, MellinIntegrable (cutIn g I) ρ.val :=
    fun ρ => mellinIntegrable_cut (hg ρ) hI
  have hIntOut : ∀ ρ : XiZeros, MellinIntegrable (cutOut g I) ρ.val :=
    fun ρ => mellinIntegrable_cut (hg ρ) hI.compl
  have heq : cutIn g I + cutOut g I = g := Set.indicator_self_add_compl I g
  have hsplit : ∀ ρ : XiZeros,
      mellinWindow (cutIn g I) ρ.val = -mellinWindow (cutOut g I) ρ.val := by
    intro ρ
    have hadd := mellinWindow_add (hIntIn ρ) (hIntOut ρ)
    rw [heq, h ρ] at hadd
    exact (add_eq_zero_iff_eq_neg.mp hadd.symm)
  unfold zeroForm zeroBilinear
  apply tsum_congr
  intro ρ
  rw [hsplit ρ, neg_mul_neg]

/-! ## (7) The involution, termwise -/

/-- **The involution, termwise.** For even `g₁`, `g₂` the bilinear term at `ρ` equals the
term at `1 − ρ` — an immediate corollary of `mellinWindow_reflect` (found already proved in
`ExplicitFormula.lean:141`, see the search run above; reused, not rebuilt). -/
theorem zeroBilinear_term_reflect {g₁ g₂ : ℝ → ℝ} (hg₁ : ∀ w, g₁ (-w) = g₁ w)
    (hg₂ : ∀ w, g₂ (-w) = g₂ w) (ρ : ℂ) :
    mellinWindow g₁ (1 - ρ) * mellinWindow g₂ (1 - ρ) = mellinWindow g₁ ρ * mellinWindow g₂ ρ := by
  rw [mellinWindow_reflect g₁ hg₁ ρ, mellinWindow_reflect g₂ hg₂ ρ]

/-! ## (8) On the critical line -/

/-- **The Mellin root on the critical line is real**, for even `g` — the sine part vanishes
by evenness, exactly `mellinWindow_critical`'s proof shape but with `MellinIntegrable`
replacing the window-derived compact-support integrability. -/
theorem mellinWindow_critical_of_even {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w) (τ : ℝ)
    (hint : MellinIntegrable g (1 / 2 + (τ : ℂ) * Complex.I)) :
    mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I) = ((∫ w, g w * Real.cos (τ * w) : ℝ) : ℂ) := by
  have hρ : (1 / 2 + (τ : ℂ) * Complex.I - 1 / 2) = (τ : ℂ) * Complex.I := by ring
  have hint' : Integrable
      (fun w : ℝ => (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ))) := by
    have h0 := hint
    unfold MellinIntegrable at h0
    rwa [hρ] at h0
  have hpt : ∀ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w) =
      ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
    intro w
    rw [show ((τ : ℂ) * Complex.I) * (w : ℂ) = ((τ : ℂ) * (w : ℂ)) * Complex.I from by ring,
      show (τ : ℂ) * (w : ℂ) = ((τ * w : ℝ) : ℂ) from by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hIntCos : Integrable (fun w : ℝ => g w * Real.cos (τ * w)) := by
    have hre := hint'.re
    have hreeq : (fun w : ℝ =>
        RCLike.re ((g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ))))
        = fun w : ℝ => g w * Real.cos (τ * w) := by
      funext w
      rw [show RCLike.re ((g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ)))
          = ((g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ))).re from rfl, hpt w]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rwa [hreeq] at hre
  have hIntSin : Integrable (fun w : ℝ => g w * Real.sin (τ * w)) := by
    have him := hint'.im
    have himeq : (fun w : ℝ =>
        RCLike.im ((g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ))))
        = fun w : ℝ => g w * Real.sin (τ * w) := by
      funext w
      rw [show RCLike.im ((g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ)))
          = ((g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * (w : ℂ))).im from rfl, hpt w]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rwa [himeq] at him
  have hsin0 : (∫ w : ℝ, g w * Real.sin (τ * w)) = 0 := by
    have h := MeasureTheory.integral_neg_eq_self
      (fun w : ℝ => g w * Real.sin (τ * w)) MeasureTheory.volume
    simp only at h
    have heq : (fun w : ℝ => g (-w) * Real.sin (τ * (-w))) =
        fun w => -(g w * Real.sin (τ * w)) := by
      funext w
      rw [hg w, show τ * (-w) = -(τ * w) by ring, Real.sin_neg]
      ring
    rw [heq] at h
    rw [MeasureTheory.integral_neg] at h
    linarith
  unfold mellinWindow
  rw [hρ]
  calc (∫ w : ℝ, (g w : ℂ) * Complex.exp (((τ : ℂ) * Complex.I) * w))
      = ∫ w : ℝ,
          ((g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) := by
        simp_rw [hpt]
    _ = (∫ w : ℝ, ((g w * Real.cos (τ * w) : ℝ) : ℂ)) +
        ∫ w : ℝ, Complex.I * ((g w * Real.sin (τ * w) : ℝ) : ℂ) :=
        MeasureTheory.integral_add (hIntCos.ofReal) (hIntSin.ofReal.const_mul Complex.I)
    _ = ((∫ w : ℝ, g w * Real.cos (τ * w) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, MeasureTheory.integral_const_mul, integral_complex_ofReal,
          hsin0]
    _ = ((∫ w : ℝ, g w * Real.cos (τ * w) : ℝ) : ℂ) := by simp

/-- **Every term is nonnegative under RH.** A zero's real part is `½` (RH), so its Mellin
root is real (the previous lemma), so the term is `xiDivisor · square ≥ 0`. -/
theorem zeroForm_term_nonneg_of_rh (hRH : RiemannHypothesis) {g : ℝ → ℝ}
    (hg : ∀ w, g (-w) = g w) (hint : ∀ ρ : XiZeros, MellinIntegrable g ρ.val) (ρ : XiZeros) :
    0 ≤ (xiDivisor ρ.val : ℝ) * (mellinWindow g ρ.val * mellinWindow g ρ.val).re := by
  have hnz : IsNontrivialZero ρ.val := (xi_zero_iff ρ.val).mp ρ.property
  have hre : ρ.val.re = 1 / 2 := hRH ρ.val hnz
  have hρeq : ρ.val = 1 / 2 + (ρ.val.im : ℂ) * Complex.I := by
    rw [show (1 / 2 : ℂ) + (ρ.val.im : ℂ) * Complex.I
        = (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I from by rw [hre]; norm_num]
    exact (Complex.re_add_im ρ.val).symm
  have hintτ : MellinIntegrable g (1 / 2 + (ρ.val.im : ℂ) * Complex.I) := by
    rw [← hρeq]; exact hint ρ
  have hval := mellinWindow_critical_of_even hg ρ.val.im hintτ
  rw [← hρeq] at hval
  rw [hval,
    show ((∫ w, g w * Real.cos (ρ.val.im * w) : ℝ) : ℂ) *
        ((∫ w, g w * Real.cos (ρ.val.im * w) : ℝ) : ℂ)
        = (((∫ w, g w * Real.cos (ρ.val.im * w)) ^ 2 : ℝ) : ℂ) from by push_cast; ring,
    Complex.ofReal_re]
  exact mul_nonneg (xiDivisor_nonneg ρ.val) (sq_nonneg _)

/-- **Vacuum nonnegativity of `zeroForm` under RH.** -/
theorem zeroForm_nonneg_of_rh (hRH : RiemannHypothesis) {g : ℝ → ℝ} (hg : ∀ w, g (-w) = g w)
    (hint : ∀ ρ : XiZeros, MellinIntegrable g ρ.val) : 0 ≤ zeroForm g := by
  unfold zeroForm zeroBilinear
  exact tsum_nonneg (fun ρ => zeroForm_term_nonneg_of_rh hRH hg hint ρ)

end RiemannHypothesis
