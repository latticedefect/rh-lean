import RiemannHypothesis.PaymentRegimes
import RiemannHypothesis.CombFloor
import RiemannHypothesis.MirrorDensity

/-!
# `PaymentEnvelope` — the payment's envelope design (statements from measured shapes)

Script 171 (dense grid, gated by 172): the full-form mirror margin is
positive at all 82 points but SAWS — smooth growth between prime-power
teeth, a drop at each new comb tooth — while the LOWER ENVELOPE climbs
(local minima 0.62 → 0.70 → 1.17 → 1.42 over L = 10 → 13). The design:

* `mirrorMargin'` — the FULL-form margin (the whole Weil form on the
  mirror mode; supersedes PaymentRegimes' near-split margin per the
  fourth catch and scripts 169/170).
* `payment_of_envelope` — PROVED: an eventually-positive lower envelope
  discharges the root's `payment_mirror_full` socket. The glue is real;
  it takes the envelope floor as an explicit hypothesis, so it is
  independent of any particular filler.

F2a/F2b note (connection map, 2026-07-05 reconciliation): the two
mechanism lemmas (`margin_smooth_growth`, `envelope_floor`) live in the
DOWNSTREAM `EnvelopeDecomposition`, which proves each frozen statement as
an assembly over its two real leaves (`smooth_growth_domination`,
`envelope_teeth_data`) — the live real-layer payment sorries. The bare-sorry
drafts once kept here were dead duplicates and have been removed
(Tom-authorized). `PaymentCompact` (:93) consumes
`EnvelopeDecomposition.envelope_floor`.

Duplicate-socket note (connection map, 2026-07-05):
`Collapse.mirror_margin_eventually_nonneg` states this same open
mathematics in collapsed coordinates — one problem, two statements;
whichever fills first serves both.
-/

namespace RiemannHypothesis.PaymentEnvelope

open MeasureTheory RiemannHypothesis.Payment

/-- The FULL-form mirror margin at length `L`: the whole Weil form on the
mirror mode (far band inside, per the fourth catch and script 169). -/
noncomputable def mirrorMargin' (L : ℝ) (hx : 1 < Real.exp L) : ℝ :=
  weilForm (Real.exp L) (mirrorMode (Real.exp L) hx)

-- F2a/F2b (the two mechanism lemmas) REMOVED here (2026-07-05 reconciliation,
-- Tom-authorized): they were bare-sorry drafts DUPLICATING
-- `EnvelopeDecomposition.margin_smooth_growth` and `EnvelopeDecomposition.envelope_floor`,
-- which prove the same frozen statements as assemblies over the real leaves and are the
-- versions everything consumes (`PaymentCompact` :93). No code path referenced these
-- copies. The live real-layer leaves are `EnvelopeDecomposition.smooth_growth_domination`
-- (:122) and `EnvelopeDecomposition.envelope_teeth_data` (:162).

/-- **The glue, PROVED**: an eventually-positive envelope floor discharges
the root's payment socket (`payment_mirror_full`'s statement). -/
theorem payment_of_envelope
    (h : ∃ (L₀ : ℝ) (c : ℝ), 0 < c ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ hx : 1 < Real.exp L, c ≤ mirrorMargin' L hx) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
  obtain ⟨L₀, c, hc, hfloor⟩ := h
  exact ⟨L₀, fun L hL hx => le_trans hc.le (hfloor L hL hx)⟩

end RiemannHypothesis.PaymentEnvelope
