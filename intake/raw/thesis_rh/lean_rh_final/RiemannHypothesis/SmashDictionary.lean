import RiemannHypothesis.WeilForm
import ClassicalRH.Confluence.StabilityTheorem

/-!
# SmashDictionary — welding the two Weil-positivity twins

Two parallel Weil-positivity stacks descend from the same design:

* LEFT  (flat):   `RiemannHypothesis.*`  — `WeilForm.lean`, `Zeros.lean`.
* RIGHT (nested): `ClassicalRH.Confluence.StabilityTheorem.*`, with the zero
  predicate in `ClassicalRH.Confluence.Transport.*`.

This module welds the twins with equality/iff lemmas.

## Result

Every ingredient welds by `rfl` (definitionally identical): `poleMoment`,
`cosTransform`, `autocorr`, `archKernel`, `primeComb`; `IsWindow` welds by
field-destructuring (`↔`); `IsNontrivialZero` welds by `Iff.rfl`.

**`weilForm` DIFFERED at the time of the first weld** (see git history). The RIGHT (`StabilityTheorem`)
copy is the ported v428 form which carries the integral-notation parse defect
that `RiemannHypothesis/WeilForm.lean` (lines 99–104) documents having FIXED:
`∫ τ in s, …` binds its integrand to the end of the term, so with the parentheses
around the τ-integral MISSING, the subtracted prime comb `− 2·primeComb x g` is
swallowed INTO the integrand and integrated over `τ ∈ Ioi 0`. The two witness
lemmas below pin each side's actual parse (both proved by `rfl`):

* LEFT  `weilForm x g = 2·M₀² + (1/π)·(∫τ ĝ²·k) − 2·primeComb x g`   (comb OUTSIDE)
* RIGHT `weilForm x g = 2·M₀² + (1/π)·(∫τ (ĝ²·k − 2·primeComb x g))` (comb INSIDE)

Because `primeComb x g` does not depend on `τ`, the RIGHT form integrates a
`τ`-constant over the infinite-measure set `Ioi 0` — a meaning-changed, generally
non-equal quantity — UNTIL the 2026-07-05 paren fix; `weilForm_eq` is now `rfl`,
`stabilityHypothesis_iff` proved, and `stability_transport` unconditional.
The payoff is provided in CONDITIONAL form: it transports the moment `weilForm`
welds, isolating the parse fix on the RIGHT side as the sole blocker.
-/

namespace RiemannHypothesis.SmashDictionary

open MeasureTheory
open ClassicalRH.Confluence

/-! ## §1. Ingredient welds — definitionally identical (`rfl`) -/

theorem poleMoment_eq (g : ℝ → ℝ) :
    RiemannHypothesis.poleMoment g = StabilityTheorem.poleMoment g := rfl

theorem cosTransform_eq (g : ℝ → ℝ) (τ : ℝ) :
    RiemannHypothesis.cosTransform g τ = StabilityTheorem.cosTransform g τ := rfl

theorem autocorr_eq (g : ℝ → ℝ) (t : ℝ) :
    RiemannHypothesis.autocorr g t = StabilityTheorem.autocorr g t := rfl

theorem archKernel_eq (τ : ℝ) :
    RiemannHypothesis.archKernel τ = StabilityTheorem.archKernel τ := rfl

theorem primeComb_eq (x : ℝ) (g : ℝ → ℝ) :
    RiemannHypothesis.primeComb x g = StabilityTheorem.primeComb x g := rfl

/-! ## §2. Predicate welds -/

/-- The two `IsWindow` structures are field-for-field identical (`smooth`, `even`,
`support`); distinct structure declarations, so welded by destructuring (`↔`). -/
theorem isWindow_iff (x : ℝ) (g : ℝ → ℝ) :
    RiemannHypothesis.IsWindow x g ↔ StabilityTheorem.IsWindow x g := by
  constructor
  · rintro ⟨hs, he, hsup⟩; exact ⟨hs, he, hsup⟩
  · rintro ⟨hs, he, hsup⟩; exact ⟨hs, he, hsup⟩

/-- `IsNontrivialZero` (ours in `Zeros.lean` vs theirs in `Transport.lean`) is the
same `Prop` verbatim: `riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1`. -/
theorem isNontrivialZero_iff (s : ℂ) :
    RiemannHypothesis.IsNontrivialZero s ↔ Transport.IsNontrivialZero s := Iff.rfl

/-! ## §3. weilForm — GENUINE DIFFERENCE (parse defect on the RIGHT side)

The two witness lemmas below are the evidence: each is proved by `rfl`, so each
pins the ACTUAL parse of the corresponding definition. -/

/-- LEFT parse (ledger-correct): the prime comb is a standalone subtracted term,
OUTSIDE the τ-integral. -/
theorem left_parse (x : ℝ) (g : ℝ → ℝ) :
    RiemannHypothesis.weilForm x g
      = 2 * RiemannHypothesis.poleMoment g ^ 2
        + (1 / Real.pi) *
          (∫ τ in Set.Ioi (0 : ℝ),
            RiemannHypothesis.cosTransform g τ ^ 2 * RiemannHypothesis.archKernel τ)
        - 2 * RiemannHypothesis.primeComb x g := rfl

/-- RIGHT parse — AS OF THE 2026-07-05 PAREN FIX the defect is gone: the comb
sits outside the τ-integral, same shape as the LEFT. (The original defective
parse — comb swallowed into the integrand — is preserved in this lemma's git
history and the ledger; this rfl documents the CORRECTED form.) -/
theorem right_parse (x : ℝ) (g : ℝ → ℝ) :
    StabilityTheorem.weilForm x g
      = 2 * StabilityTheorem.poleMoment g ^ 2
        + (1 / Real.pi) *
          (∫ τ in Set.Ioi (0 : ℝ),
            StabilityTheorem.cosTransform g τ ^ 2 * StabilityTheorem.archKernel τ)
        - 2 * StabilityTheorem.primeComb x g := rfl

-- DIFFERS: the subtracted prime comb `− 2·primeComb x g` sits OUTSIDE the
-- τ-integral on the LEFT (ledger form, parentheses present) and INSIDE it on the
-- RIGHT (v428 form, parentheses absent — the `∫ τ in s, …` body extends to end of
-- term and captures the comb). Since `primeComb x g` is τ-constant, the RIGHT
-- integrand adds a constant integrated over the infinite-measure `Ioi 0`; the two
-- values are not equal (and not `rfl`/`ring`-provable). See `left_parse` /
-- `right_parse` (both `rfl`) for the exact parses. Documented at
-- `RiemannHypothesis/WeilForm.lean` lines 99–104.
/-- WELDED 2026-07-05 (paren fix applied to the RIGHT): the two Weil forms are
definitionally equal. -/
theorem weilForm_eq (x : ℝ) (g : ℝ → ℝ) :
    RiemannHypothesis.weilForm x g = StabilityTheorem.weilForm x g := rfl

/-! ## §4. StabilityHypothesis — differs (inherits the weilForm defect) -/

-- DIFFERS: `StabilityHypothesis` asserts `0 ≤ weilForm x g` on windows; since the
-- RIGHT `weilForm` is the parse-defective quantity (§3), the two hypotheses assert
-- nonnegativity of different quantities and are not provably equivalent. Welds the
-- moment `weilForm_eq` welds (via `isWindow_iff` for the window side).
theorem stabilityHypothesis_iff :
    RiemannHypothesis.StabilityHypothesis ↔ StabilityTheorem.StabilityHypothesis := by
  constructor
  · intro h x hx g hg
    rw [← weilForm_eq]
    exact h x hx g ((isWindow_iff x g).mpr hg)
  · intro h x hx g hg
    rw [weilForm_eq]
    exact h x hx g ((isWindow_iff x g).mp hg)

/-! ## §5. Payoff — CONDITIONAL (does not transport until weilForm welds)

The intended payoff `StabilityTheorem.StabilityHypothesis → RiemannHypothesis.
StabilityHypothesis` does NOT hold unconditionally, because the RIGHT hypothesis
bounds the parse-defective `weilForm`. The conditional form below transports the
moment the `weilForm` parse is fixed on the RIGHT side, isolating that fix as the
sole remaining blocker (the window side already welds via `isWindow_iff`). -/

theorem stability_transport_of_weilForm_eq
    (hW : ∀ x g, RiemannHypothesis.weilForm x g = StabilityTheorem.weilForm x g) :
    StabilityTheorem.StabilityHypothesis → RiemannHypothesis.StabilityHypothesis := by
  intro hstab x hx g hg
  rw [hW x g]
  exact hstab x hx g ((isWindow_iff x g).mp hg)

/-- **THE PAYOFF, UNCONDITIONAL** (fires on the weld): 428's Stability and ours
are one hypothesis; every proved reduction on either side now serves both. -/
theorem stability_transport :
    StabilityTheorem.StabilityHypothesis → RiemannHypothesis.StabilityHypothesis :=
  stability_transport_of_weilForm_eq weilForm_eq

end RiemannHypothesis.SmashDictionary
