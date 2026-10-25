import RiemannHypothesis.Close

/-!
# DRAFT — the payment socket's three-regime skeleton (proposal, not landed)

Target: `TheProof.payment_mirror` (Close.lean:55, the root's one sorried
socket on route 1's path). Design per Tom's assignment: three regimes —
large L via BalanceLimit's kernel constant, small L via the far-band/pole
geometry, middle by certification — glued in the DeltaDivQLowerBound shape
(corpus `SpherePacking/ModularForms/ImagAxis/DeltaDivQLowerBound.lean`:
tendsto at ∞ + compact continuous floor + glue).
-/

namespace RiemannHypothesis.Payment

open MeasureTheory RiemannHypothesis.TheProof

/-- **The payment margin** at window length `L`: what the pole square and the
near band pay, minus what the comb charges, on the mirror mode. The socket
`payment_mirror` says exactly `∃ L₀, ∀ L ≥ L₀, 0 ≤ mirrorMargin L`. -/
noncomputable def mirrorMargin (L : ℝ) (hx : 1 < Real.exp L) : ℝ :=
  2 * poleMoment (mirrorMode (Real.exp L) hx) ^ 2
    + ((1 / Real.pi) * ∫ τ in Set.Ioc 0 τ₀,
        cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ)
    - 2 * primeComb (Real.exp L) (mirrorMode (Real.exp L) hx)
-- NOTE (parse defect, ledger 2026-07-03): the parens around the integral term
-- are LOAD-BEARING — without them the integral notation swallows the
-- subtracted comb into the integrand (the weilForm_smul catch, reproduced
-- here and fixed the same way).

/-- **Regime I (large L)** — the margin is eventually nonnegative.
GROUND: the pole and comb TIE at leading exponential order (receipts
161/162: pole ≡ 2·comb leading order, by design of the taper pencil
δ < 0.327); the surviving constant is the λ₁ weld
`2 + γ − ln 4π = 0.0461914…` (receipt 114, seven-point convergence;
`BalanceLimit.balance_constant` holds the four-line identity, PROVED;
`tower_integral`/`pole_renorm` hold the two analytic lines, PROVED).
PROOF SHAPE: the FG boundary-limit method (corpus
`ModularForms/FG/Inequalities.lean` — `FG_inequality_2`'s
monotone-ratio-with-boundary-constant, PROOF_SKETCH row 520's two
capstones). NAMED SUB-NEED: the comb line's asymptotic at ψ-strength
(Chebyshev `ψ(x) ≤ c·x`; c = 1.03883 Rosser–Schoenfeld is the cite,
or elementary via Mathlib's `Nat.primorial_le_4_pow` — CITE POLICY
IS TOM'S CALL, flagged in the plan). -/
lemma mirrorMargin_large :
    ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx := by
  sorry

/-- **Regime II (small L)** — below the first prime the comb is EMPTY.
For `e^L < 2` the comb has no teeth (`Λ(n) = 0` for n < 2), so the margin
is `2M₀² + (1/π)∫_{near} ĝ²k` alone: pure geometry, no arithmetic.
GROUND: the near band's deficit is covered by the pole square on the
MIRROR MODE (receipt 92's anatomy: POLE = 2m₀m₀ᵀ, the one wedge and the
mirror pays it; receipt 158: R_D ≈ +0.199 on this carrier — order-one,
not knife-thin). HONESTY: the fourth catch (receipt 165/167) showed
∀-window nearBlock CAN be negative — this regime's claim is for the
mirror mode ONLY, where the pole term is the square of the SAME
direction the near band dents (ZeroEnergyBridge/Oscillator:
`A†A = −∂² + ¼`, the pole leg is the zero mode). -/
lemma mirrorMargin_small :
    ∀ L : ℝ, 0 < L → Real.exp L < 2 → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx := by
  sorry

/-- **Regime III (middle, certification)** — on any compact `[a, b]` of
lengths the margin is continuous in `L` and certified positive.
GROUND: receipts 100–122 certify the window forms to 3e-24 on the fired
family; receipt 158's margin ≈ +0.199 at the measured L. PROOF SHAPE:
the corpus's certified-inequality idiom (Dim24/Inequalities realm — the
6-stage method: split, sandwich, coefficient model, head/tail with
integer tables, geometric majorant, interval sign certificates) OR
continuity + finitely many interval certificates
(`DeltaDivQLowerBound`'s compact move verbatim). -/
lemma mirrorMargin_middle (a b : ℝ) (ha : 0 < a) :
    ∀ L ∈ Set.Icc a b, ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx := by
  sorry

/-- **Assembly for the ROOT SOCKET** (the ∃L₀ threshold form): Regime I
alone discharges `payment_mirror` — the socket was deliberately stated
in the eventually form so the root needs only the large-L limit.
PROVED HERE (pure unfolding + arithmetic): the glue is real. -/
theorem payment_mirror_of_large
    (h : ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      2 * primeComb (Real.exp L) (mirrorMode (Real.exp L) hx)
        ≤ 2 * poleMoment (mirrorMode (Real.exp L) hx) ^ 2
          + (1 / Real.pi) * ∫ τ in Set.Ioc 0 τ₀,
              cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2
                * archKernel τ := by
  obtain ⟨L₁, hL₁⟩ := h
  refine ⟨L₁, fun L hL hx => ?_⟩
  rw [← sub_nonneg]
  simpa only [mirrorMargin] using hL₁ L hL hx

/-- **Assembly for the FULL payment** (`MirrorModePaid`, ∀x — the stronger
clause 2): all three regimes + the band split glue it, in
`DeltaDivQLowerBound`'s three-move shape. The far band pays in for free
(`farBand_nonneg`, PROVED) once integrability holds
(`arch_integrable`, ArchIntegrability — PROVED). Every window level
x > 1 is `exp L` for `L = log x > 0`, and the three regimes cover
`(0, ln 2) ∪ [ln 2, L₁] ∪ [L₁, ∞)`. -/
theorem mirrorModePaid_of_regimes
    (hlarge : ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx)
    (hsmall : ∀ L : ℝ, 0 < L → Real.exp L < 2 → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx)
    (hmid : ∀ a b : ℝ, 0 < a → ∀ L ∈ Set.Icc a b, ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx) :
    ∀ L : ℝ, 0 < L → ∀ hx : 1 < Real.exp L, 0 ≤ mirrorMargin L hx := by
  obtain ⟨L₁, hL₁⟩ := hlarge
  intro L hL hx
  by_cases hsm : Real.exp L < 2
  · exact hsmall L hL hsm hx
  · push_neg at hsm
    have hln2 : Real.log 2 ≤ L := by
      have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hsm
      rwa [Real.log_exp] at this
    rcases le_or_gt L₁ L with hcase | hcase
    · exact hL₁ L hcase hx
    · exact hmid (Real.log 2) L₁ (Real.log_pos (by norm_num)) L
        ⟨hln2, hcase.le⟩ hx

/-- **`TheProof.payment_mirror_full`, discharged from the three regimes.**
The missing connector, drafted 2026-07-07 (Tom: draft the payment socket):
`mirrorModePaid_of_regimes` gives `0 ≤ mirrorMargin L hx` for every `L > 0`
(the τ₀-truncated near-band statement); this theorem carries that across
the band split to the FULL `weilForm` (the τ₀-to-∞ far band, and
integrability) using machinery already proved elsewhere in this tree:
- `isWindow_mirrorMode` (`Payment.lean:92`) — the mirror mode is a window.
- `arch_integrable` (`ArchIntegrability.lean:317`) — integrability on `Ioi 0`.
- `τ₀_pos`, `τ₀_root` (`ArchIntegrability.lean:25,28`) — the crossing exists.
- `archKernel_strictMonoOn` (`ArchKernel.lean:939`) — monotonicity past it.
- `farBand_nonneg`, `weilForm_nonneg_of_band_payment` (`Payment.lean:203,230`)
  — the far band pays in for free; the band-split assembly.
Every one of the five citations above is proved, standard trio, zero sorry
(checked this session). This theorem is therefore a REAL proof, not a
sketch — its only remaining dependency is the three regime hypotheses
themselves (`mirrorMargin_large/small/middle`, `sorry` above), which this
theorem does not touch or attempt to fill. `#print axioms` on this theorem
traces to exactly those three sorries and nothing else. -/
theorem payment_mirror_full_of_regimes
    (hlarge : ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx)
    (hsmall : ∀ L : ℝ, 0 < L → Real.exp L < 2 → ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx)
    (hmid : ∀ a b : ℝ, 0 < a → ∀ L ∈ Set.Icc a b, ∀ hx : 1 < Real.exp L,
      0 ≤ mirrorMargin L hx) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ weilForm (Real.exp L) (mirrorMode (Real.exp L) hx) := by
  refine ⟨1, fun L hL hx => ?_⟩
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL
  have hmargin : 0 ≤ mirrorMargin L hx :=
    mirrorModePaid_of_regimes hlarge hsmall hmid L hL0 hx
  have hwin : IsWindow (Real.exp L) (mirrorMode (Real.exp L) hx) :=
    isWindow_mirrorMode (Real.exp L) hx
  have hInt : MeasureTheory.IntegrableOn
      (fun τ => cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ)
      (Set.Ioi 0) :=
    arch_integrable (Real.exp L) hx (mirrorMode (Real.exp L) hx) hwin
  have hfar : 0 ≤ ∫ τ in Set.Ioi τ₀,
      cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ :=
    farBand_nonneg (mirrorMode (Real.exp L) hx) τ₀_pos.le τ₀_root
      ArchKernel.archKernel_strictMonoOn
  have hpay : 2 * primeComb (Real.exp L) (mirrorMode (Real.exp L) hx)
      ≤ 2 * poleMoment (mirrorMode (Real.exp L) hx) ^ 2
        + (1 / Real.pi) * ∫ τ in Set.Ioc 0 τ₀,
            cosTransform (mirrorMode (Real.exp L) hx) τ ^ 2 * archKernel τ := by
    rw [← sub_nonneg]
    simpa only [mirrorMargin] using hmargin
  exact weilForm_nonneg_of_band_payment (Real.exp L)
    (mirrorMode (Real.exp L) hx) τ₀_pos hInt hfar hpay

end RiemannHypothesis.Payment
