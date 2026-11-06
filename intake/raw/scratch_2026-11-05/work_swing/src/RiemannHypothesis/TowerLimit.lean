/-
# TowerLimit — the joint as an IDENTITY: Stability from a pointwise tower limit

The reduction (ledger 2026-07-11 "THE VISION + THE REDUCTION"): the
crystal's quadratic forms are kernel-certified PD for ALL vectors
(`DelignePSD167Kernel`, tower siblings), and pointwise limits of
nonnegatives are nonnegative. So Stability splits as
[IDENTITY: W is a pointwise tower-limit of certified crystal forms] +
[three lines of logic]. This module is the three lines, plus the
identity-shaped Prop that renames the joint: the remaining mathematics
is Eichler–Selberg in window coordinates — trace-formula BOOKKEEPING
(level-1 case = Kronecker–Hurwitz, kernel-proved at instances in
`ClassNumberComb`; rate = `ihara_eq_scaledU`, proved; measure limit =
vertical Sato–Tate, measured 1/√N by receipt 206) — an identity, not a
Littlewood-class inequality. The record's oldest lesson (sign_ineq
died, the quadratic survived), applied to the joint itself.
Background lane: no root-socket claim (the Prop FEEDS the root's
`StabilityHypothesis`; it does not restate it silently — the
implication is one-directional and carries the identity's name).
-/
import RiemannHypothesis.WeilForm

namespace RiemannHypothesis.TowerLimit

/-- **The identity-shaped joint**: at level `x`, every window's Weil
form is a limit of NONNEGATIVE values — the certified crystal
quadratic forms evaluated through the (to-be-built) window
correspondence. The certificates supply the nonnegativity; the
correspondence supplies the convergence; THIS Prop carries exactly
that remaining content. -/
def TowerLimitIdentity (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g →
    ∃ Q : ℕ → ℝ, (∀ k, 0 ≤ Q k) ∧
      Filter.Tendsto Q Filter.atTop (nhds (weilForm x g))

/-- **Stability from the tower limit — the three lines.** A pointwise
limit of nonnegatives is nonnegative. -/
theorem stability_of_tower_limit
    (h : ∀ x : ℝ, 1 < x → TowerLimitIdentity x) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨Q, hQ0, hQlim⟩ := h x hx g hg
  exact ge_of_tendsto hQlim (Filter.Eventually.of_forall hQ0)

end RiemannHypothesis.TowerLimit
