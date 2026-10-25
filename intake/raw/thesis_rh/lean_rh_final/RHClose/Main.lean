import RHClose.Core
import RHClose.Drive
import RHClose.PolyaCasimir
import RHClose.ThetaKernelTransform
import RHClose.LeeYangDoor
import RiemannHypothesis.TowerLimitClosed
import RiemannHypothesis.PairGram

/-!
# RHClose.Main — the final theorem, with the joint in its type

The proof of the Riemann Hypothesis in this base is the frame (proved, `RHClose.Core`) applied
to ONE missing theorem, the joint. Until the joint is proved it appears here as a hypothesis in
the type of the final theorem — never as an axiom. Definition of done: these theorems lose their
hypothesis and `#print axioms` on the result is `[propext, Classical.choice, Quot.sound]`.

Two coordinate systems for the same joint (`TheSwing.stability_iff_rh` and
`LeeYangBridge.rh_of_leeYangRepresentation` are both pure trio):
* the zero side — a Lee–Yang representation of Ξ (the drive, plan 2026-09-03);
* the window side — Stability of the Weil form (the meter every candidate is checked against).
-/

namespace RHClose

/-- RH from a Lee–Yang representation of Ξ — the drive's coordinates. -/
theorem riemann_hypothesis_of_representation
    (h : RiemannHypothesis.LeeYangBridge.LeeYangRepresentation) :
    RiemannHypothesis.RiemannHypothesis :=
  RiemannHypothesis.LeeYangBridge.rh_of_leeYangRepresentation h

/-- RH from Stability of the Weil form on windows — the meter's coordinates. -/
theorem riemann_hypothesis_of_stability (h : RiemannHypothesis.StabilityHypothesis) :
    RiemannHypothesis.RiemannHypothesis :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mp h

/-- RH from a WEIGHTED Lee–Yang representation of Ξ (`RHClose/LeeYangDoor.lean`): centered
approximants with site frequencies `ω_i > 0` and the phase `e^{-i s Ω t/2}` — the door the
primon coordinates (`ω_p = log p`, fugacity `p^{½-s}`) enter through. This is the joint's type
after the correction of ledger 2026-09-03rr §A (the typed `LeeYangRepresentation` above carries
its Wick phase in the wrong place; `LeeYangDoor.typedApproximant_phase_real`). -/
theorem riemann_hypothesis_of_weighted_representation
    (h : RHClose.LeeYangDoor.LeeYangRepresentationWeighted) :
    RiemannHypothesis.RiemannHypothesis :=
  RHClose.LeeYangDoor.rh_of_leeYangRepresentationWeighted h

/-- RH from a CENTERED diagonal Lee–Yang representation of Ξ (`ω ≡ 1`). -/
theorem riemann_hypothesis_of_centered_representation
    (h : RHClose.LeeYangDoor.LeeYangRepresentationCentered) :
    RiemannHypothesis.RiemannHypothesis :=
  RHClose.LeeYangDoor.rh_of_leeYangRepresentationCentered h

/-! ## The strongest close the tree actually proves

Everything above needs a hypothesis covering ALL levels. The width induction does better: its base
is DISCHARGED UNCONDITIONALLY (`TheClose.stability_unconditional_band`, from
`TheSwing.exists_stability_region_unconditional`), so the residual is the step alone. This section
assembles the pieces that already exist — no new mathematics — into the sharpest statement available.
-/

/-- **RH from the width-induction step alone.** The base needs no hypothesis, no certificate and no
Sage numerics; the entire residual is `StepClosure c` — at every rung of one geometric ladder, a
smooth even cutoff `χ` with (i) flank positivity of `g·(1−χ)` at the wider level and (ii) the
Cauchy–Schwarz bound between the inner and outer pieces. Composition of two proved pure-trio
theorems, `TheClose.stability_of_step_closure` and `TheSwing.stability_iff_rh`. -/
theorem riemann_hypothesis_of_step_closure {c : ℝ} (hc : 1 < c)
    (h : RiemannHypothesis.TheClose.StepClosure c) :
    RiemannHypothesis.RiemannHypothesis :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mp
    (RiemannHypothesis.TheClose.stability_of_step_closure hc h)

/-- **RH from the atomic zero-side identity.** Also pure trio. Recorded next to the step close so the
two residuals sit side by side, with the honest note that `TowerLimitClosed`'s own docstring prices
`AtomicZeroSide` at RH strength — it is a door, not a reduction. -/
theorem riemann_hypothesis_of_atomic_zero_side
    (h : RiemannHypothesis.TowerLimitClosed.AtomicZeroSide) :
    RiemannHypothesis.RiemannHypothesis :=
  RiemannHypothesis.TowerLimitClosed.riemann_hypothesis_of_atomic h

/-- **The knife, imported.** `PairGram.pair_cauchy_schwarz` derives the 2×2 minor inequality FROM
Stability, so it refutes rather than supplies: two windows violating it disprove RH. Stated here to
record that it cannot discharge `StepClosure`'s condition (ii) — `g·χ` is a window at the inner level
but `g·(1−χ)` is not, so the cross term is irreducibly between two levels. -/
theorem knife_pair_minor (x : ℝ) (hx : 1 < x)
    (hstab : RiemannHypothesis.StabilityHypothesis) (g₁ g₂ : ℝ → ℝ)
    (hexp : ∀ t : ℝ, RiemannHypothesis.weilForm x (fun w => g₁ w + t * g₂ w)
      = RiemannHypothesis.weilForm x g₂ * t ^ 2
        + 2 * RiemannHypothesis.PairGram.weilFormBilinear x g₁ g₂ * t
        + RiemannHypothesis.weilForm x g₁)
    (hclosed : ∀ t : ℝ, RiemannHypothesis.IsWindow x (fun w => g₁ w + t * g₂ w)) :
    RiemannHypothesis.PairGram.weilFormBilinear x g₁ g₂ ^ 2
      ≤ RiemannHypothesis.weilForm x g₁ * RiemannHypothesis.weilForm x g₂ :=
  RiemannHypothesis.PairGram.pair_cauchy_schwarz x hx hstab g₁ g₂ hexp hclosed

end RHClose
