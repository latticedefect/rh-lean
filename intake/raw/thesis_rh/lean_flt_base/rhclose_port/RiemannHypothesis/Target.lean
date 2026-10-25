import RiemannHypothesis.WeilForm

/-!
# The target: RH from a perfect square

The end of the proof, stated first. The library is built backward from this
file: everything below it exists to discharge `NormIdentityExists`.

* `rh_of_norm_identity` — any `T` with `W_x(g) = ‖T x g‖²` on windows yields
  RH. One cite axiom in the chain (`weil_criterion_windows`, Weil 1952);
  otherwise the standard trio.
* `NormIdentityExists` / `rh_of_norm_identity_exists` — the same target as a
  single `Prop`: the open joint (P) in formal shape.

The open mathematics is `NormIdentityExists` (equivalently
`StabilityHypothesis`) — a named hypothesis, never a sorry, never an axiom.

## Physical reading (the disguise map)

`W_x(g) = ‖T g‖²` is **the Born rule in disguise**: the vacuum energy of the
window is a probability amplitude squared. This is the only move that has
ever closed a Riemann Hypothesis — Weil's function-field proof exhibits the
Frobenius eigenvalue count as an intersection-form square; here the same
sentence is asked of the ζ-window form. Squares are not negative; exhibiting
the square IS the proof. The same shape appears in the sphere-packing corpus
as the Cohn–Elkies dual side (the summed Fourier terms conjugate-pair into
`(𝓕f ≥ 0)·|Σ e|²`) and in Delsarte (every k ≥ 1 Gegenbauer term is a Gram
square): in all three carriers, the matter modes pay as squares and only the
constant/photon mode carries the bound.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/CloseTarget.lean`, ported
2026-07-03; the finite-dimensional payment lemma stays in 428 until the
certificate work (Step 3) needs it.
-/

namespace RiemannHypothesis

/-- **RH from a perfect square.** If some map `T` into a seminormed group
represents the truncated Weil form as `W_x(g) = ‖T x g‖²` on every window,
then every nontrivial zero of ζ has real part `½`. "Squares are not negative"
composed with Weil's criterion. -/
theorem rh_of_norm_identity {H : Type*} [SeminormedAddGroup H]
    (T : ℝ → (ℝ → ℝ) → H)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖T x g‖ ^ 2) :
    RiemannHypothesis :=
  vacuum_stability_implies_rh (stability_of_norm_identity T h)

/-- **The open joint (P), quantified once**: there is a pointwise square
representation of the Weil form on windows. -/
def NormIdentityExists : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ r : ℝ, weilForm x g = r ^ 2

/-- **The target, as one implication:** the square representation implies RH. -/
theorem rh_of_norm_identity_exists (h : NormIdentityExists) :
    RiemannHypothesis :=
  vacuum_stability_implies_rh (stability_of_sq_representation h)

/-! ## The strategy: one line, one payment

The open joint decomposes into two named statements (2026-07-03; the
tight-binding mechanism: the mass term `m(σ) = (K₃−K₂)(σ−½)` is linear
through ½, so the only massless direction of the window form is the mirror
mode — everything else is gapped).

* `OneLinePayment` — at every level there is a distinguished window (the
  mirror mode) such that any window with negative Weil form lies on its
  line, and the form is nonnegative there (the pole pays the line).
  Measured: the negative set has exactly one direction at every window and
  L-function probed (receipts 92/95/96/112/119); the pole counterweight
  covers it (155/156, five digits).
* `stability_of_one_line_payment` — the compose, PROVED: since `weilForm`
  is homogeneous quadratic in the window, one-line confinement plus payment
  on the line forces `W ≥ 0` everywhere. No finite-dimensional reduction
  needed — pure scaling.

Physical reading: a quadratic vacuum energy whose only flat direction is
the reflection mode, prepaid by the pole, is stable. The two open
statements are the rigidity theorem (gap on the complement of the mirror
line) and the payment inequality (the certified 155/156 ground).

HONESTY NOTE (ledger, 2026-07-03): clause 1 read literally can only hold
vacuously — a window with strictly negative form has an open neighborhood
of negative windows (continuity of a quadratic form), so the negative set
is never literally confined to one line unless it is empty.
`OneLinePayment` is therefore logically EQUIVALENT to `StabilityHypothesis`
(take d := 0 under Stability); its value is the strategy SHAPE — the two
named sub-targets (the rigidity mechanism and the payment) that organize
the attack. The corpus-native execution of that shape is the Delsarte
assembly: choose the metric so all-but-one sector is a manifest Gram
square and the pole pays the remaining sector. -/

/-- `weilForm` is homogeneous of degree 2 in the window. -/
theorem weilForm_smul (x : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    weilForm x (fun w => t * g w) = t ^ 2 * weilForm x g := by
  have hpole : poleMoment (fun w => t * g w) = t * poleMoment g := by
    unfold poleMoment
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext w; ring
  have hcos : ∀ τ, cosTransform (fun w => t * g w) τ = t * cosTransform g τ := by
    intro τ
    unfold cosTransform
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext w; ring
  have hauto : ∀ s, autocorr (fun w => t * g w) s = t ^ 2 * autocorr g s := by
    intro s
    unfold autocorr
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext w; ring
  have hcomb : primeComb x (fun w => t * g w) = t ^ 2 * primeComb x g := by
    unfold primeComb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hauto]; ring
  unfold weilForm
  rw [hpole, hcomb]
  have harch :
      (∫ τ in Set.Ioi (0 : ℝ), cosTransform (fun w => t * g w) τ ^ 2 * archKernel τ)
        = t ^ 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [hcos]; ring
  rw [harch]; ring

/-- **The strategy's two open statements, as one `Prop`** (the one-relation
law + the payment): at every level, a distinguished mirror mode whose line
confines the negative set, with the form nonnegative on it. -/
def OneLinePayment : Prop :=
  ∀ x : ℝ, 1 < x → ∃ d : ℝ → ℝ,
    (∀ g : ℝ → ℝ, IsWindow x g → weilForm x g < 0 → ∃ t : ℝ, g = fun w => t * d w) ∧
    0 ≤ weilForm x d

/-- **The compose (PROVED): one line + one payment ⟹ Stability.** Pure
quadratic homogeneity: a window with negative form lies on the paid line,
where the form is a nonnegative multiple of the payment — contradiction. -/
theorem stability_of_one_line_payment (h : OneLinePayment) :
    StabilityHypothesis := by
  intro x hx g hg
  by_contra hneg
  push_neg at hneg
  obtain ⟨d, hline, hpay⟩ := h x hx
  obtain ⟨t, ht⟩ := hline g hg hneg
  have : weilForm x g = t ^ 2 * weilForm x d := by
    rw [ht, weilForm_smul]
  nlinarith [sq_nonneg t]

/-- **RH from one line and one payment.** -/
theorem rh_of_one_line_payment (h : OneLinePayment) :
    RiemannHypothesis :=
  vacuum_stability_implies_rh (stability_of_one_line_payment h)

end RiemannHypothesis
