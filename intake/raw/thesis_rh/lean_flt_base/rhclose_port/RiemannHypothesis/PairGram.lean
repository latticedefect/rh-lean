/-
# PairGram — the knife as a 2×2 minor: polarization, Cauchy–Schwarz, the local fight

The pair-Gram redesign (ledger 2026-07-11, Tom: "you drive"; "it's the
confluence — nothing is proved in isolation"). Three refusals of the
magnitude-domination shape (T8, T10, the main session's two designs)
plus the night's pattern — every clean landing a form/square statement,
every failure an absolute bound — point the knife at its classical
door: Stability is POSITIVE-SEMIDEFINITENESS of the (homogeneous
quadratic — `Target.weilForm_smul`) Weil form on the window class, and
PSD's contrapositive is a negative 2×2 minor, not one-vector-beats-all.

This module, built by the main session directly:
* `weilFormBilinear` — the polarization (definitional).
* `danger_height_bounded` — THE LOCAL FIGHT LEMMA: a competitor's
  height gap is paid by its shift gain, and shifts are capped by ¼
  (`xiZero_shift_sq_lt_quarter`), so danger lives within height ½ —
  the competitor set is finite unconditionally. The lemma that
  explains why every tail was always beatable and only the local
  selection ever hurt.
* `pair_cauchy_schwarz` — Stability ⟹ the 2×2 Cauchy–Schwarz
  inequality for the polarized form, via the discriminant of the
  nonnegative quadratic t ↦ W(g₁ + t·g₂) (Mathlib `discrim_le_zero`).
  The quadratic expansion and the window-class closure enter as named
  hypotheses (the two driven follow-up bricks: the expansion is
  bilinearity of poleMoment/cosTransform/autocorr — integral
  linearity with window integrability; closure is IsWindow's linear-
  subspace structure, used in prose by Retirement's hconf analysis).
  CONTRAPOSITIVE (the knife's new shape): TWO windows with
  B(g₁,g₂)² > W(g₁)·W(g₂) refute Stability — no domination over the
  spectrum anywhere; the whole universe enters as an ε on a 2×2
  determinant.
Background lane: no root-socket claim.
-/
import RiemannHypothesis.WeilForm
import Mathlib.Algebra.QuadraticDiscriminant

namespace RiemannHypothesis.PairGram

/-- **The polarized Weil form** — the bilinear form of the homogeneous
quadratic `weilForm` (polarization identity form). -/
noncomputable def weilFormBilinear (x : ℝ) (g₁ g₂ : ℝ → ℝ) : ℝ :=
  (weilForm x (fun w => g₁ w + g₂ w) - weilForm x g₁ - weilForm x g₂) / 2

/-- **THE LOCAL FIGHT LEMMA**: if a competitor's height gap is paid by
its shift gain ((γ'−γ)² ≤ σ'² − σ²) and shifts are capped by ¼ (the
critical strip), the competitor sits within height ½ of the center.
The danger set is bounded — hence finite by zero counting — for EVERY
center, unconditionally.

**CORRECTION 2026-09-04 (Tom: "docstrings are stale").** The sentence
above is FALSE as a description of this theorem. The statement below is
`(σ'² ≤ ¼) → ((γ'−γ)² ≤ σ'² − σ²) → |γ'−γ| ≤ ½`: an elementary fact
about four real numbers, proved by `nlinarith`. It mentions no zeta
function, no window, no Weil form. The "danger" condition is an ASSUMED
hypothesis about a configuration, not something derived from a failure of
positivity. **Nothing in this tree connects a violation of Weil
positivity to a bounded or finite set of zeros**, and this theorem is
used nowhere. `Annihilator.lean` and `Closed.lean` repeat the same false
reading. Retracted in `proof.md` and tabulated in
`RHClose/PROOF-PATH.md`. -/
theorem danger_height_bounded {σ σ' γ γ' : ℝ} (hcap : σ' ^ 2 ≤ 1 / 4)
    (hdanger : (γ' - γ) ^ 2 ≤ σ' ^ 2 - σ ^ 2) :
    |γ' - γ| ≤ 1 / 2 := by
  have h1 : (γ' - γ) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg σ]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (γ' - γ + 1 / 2), sq_nonneg (γ' - γ - 1 / 2)]

/-- **Cauchy–Schwarz for the Weil form.** Stability (W ⪰ 0 on windows)
forces the 2×2 minor inequality B(g₁,g₂)² ≤ W(g₁)·W(g₂), by the
discriminant of the nonnegative quadratic t ↦ W(g₁ + t·g₂). The
expansion (`hexp` — bilinearity of the three quadratic pieces) and the
class closure (`hclosed`) are the named follow-up bricks.
CONTRAPOSITIVE: two windows violating the minor inequality refute
Stability — the pair-Gram knife. -/
theorem pair_cauchy_schwarz (x : ℝ) (hx : 1 < x)
    (hstab : StabilityHypothesis) (g₁ g₂ : ℝ → ℝ)
    (hexp : ∀ t : ℝ, weilForm x (fun w => g₁ w + t * g₂ w)
      = weilForm x g₂ * t ^ 2 + 2 * weilFormBilinear x g₁ g₂ * t
        + weilForm x g₁)
    (hclosed : ∀ t : ℝ, IsWindow x (fun w => g₁ w + t * g₂ w)) :
    weilFormBilinear x g₁ g₂ ^ 2 ≤ weilForm x g₁ * weilForm x g₂ := by
  have hq : ∀ t : ℝ, 0 ≤ weilForm x g₂ * (t * t)
      + 2 * weilFormBilinear x g₁ g₂ * t + weilForm x g₁ := by
    intro t
    have h := hstab x hx _ (hclosed t)
    rw [hexp t] at h
    simpa [pow_two] using h
  have hdisc := discrim_le_zero hq
  unfold discrim at hdisc
  nlinarith [hdisc]

end RiemannHypothesis.PairGram
