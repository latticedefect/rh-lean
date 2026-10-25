/-
# ConfluenceClose — RH from EITHER independent joint, pure trio

The thesis's own claim about this problem is that it is a CONFLUENCE,
not a chain: the conclusion is over-determined, reachable from
independent directions. This module states that over-determination as
one kernel object (ledger 2026-07-10 "continued 14", statement fixed
there): the Riemann Hypothesis follows from EITHER of the tree's two
independent open joints —

1. `ClassicalRH.KestenMcKay.EichlerSelbergHypothesis` — the arithmetic
   joint: ζ(s)ζ(s−1) ≠ 0 in the strip (Eichler–Selberg localization;
   the lane of `TheProof.riemann_hypothesis`, Close.lean, the canonical).
   With the resolvent premise proved, the physics lane's
   `sigma_localization_from_resolvent` residual content collapses to
   this same Prop (Retirement.lean's cross-linking section).

2. `Transport.TransportHypothesis` — the spectral joint: the dressed
   Berry–Keating operator's self-adjointness on the theta sector, whose
   eigenvalues then must be real, pinning every zero to the line
   (`Retirement.riemann_hypothesis_of_transport`). Shares NO hypothesis
   with joint 1.

`#print axioms` on the close: `[propext, Classical.choice, Quot.sound]`
— ZERO project axioms, zero sorryAx; every open joint visible in the
TYPE (the tree's 2026-07-08 honest-pattern convention), two independent
ways in. The axiom-form lanes (FreshClose: two named axioms;
CertificateClose: one, pending the kernel certificate) stand additively
alongside.
-/
import RiemannHypothesis.Retirement

namespace RiemannHypothesis.ConfluenceClose

/-- **THE CONFLUENCE CLOSE**: the Riemann Hypothesis from EITHER
independent joint — the arithmetic one (Eichler–Selberg localization)
or the spectral one (transport/self-adjointness). Pure trio; the
over-determination of the thesis as a single kernel object. -/
theorem riemann_hypothesis_confluence_close
    (h : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis ∨
      Transport.TransportHypothesis) :
    RiemannHypothesis :=
  h.elim TheProof.riemann_hypothesis riemann_hypothesis_of_transport

/-- The classical shape (parity with the ClassicalRH lanes' statements). -/
theorem riemann_hypothesis_confluence_close_classical
    (h : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis ∨
      Transport.TransportHypothesis) :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  fun s hzero hpos hlt =>
    riemann_hypothesis_confluence_close h s ⟨hzero, hpos, hlt⟩

end RiemannHypothesis.ConfluenceClose
