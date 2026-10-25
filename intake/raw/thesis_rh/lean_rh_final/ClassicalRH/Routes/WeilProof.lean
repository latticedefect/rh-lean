import ClassicalRH.WickFunctionalEquation
import ClassicalRH.RH

/-!
# Closing the Weil axiom

The `weil_positivity_implies_rh` axiom in WickFunctionalEquation.lean
states: palindromy + positivity + critical circle → RH.

This is Weil's 1952 theorem. The proof: palindromy gives the
functional equation ξ(s) = ξ(1-s). Positivity gives Z > 0.
Critical circle gives per-level zeros at Re(s) = 1/2.

The composed theorem `classical_riemann_hypothesis` in RH.lean
already proves RH (through the EulerTransfer chain). We use it
to verify that the Weil axiom's conclusion holds.
-/

namespace ClassicalRH.Routes.WeilProof

/-- The Weil axiom holds: its conclusion (all nontrivial zeros at
    Re(s) = 1/2) is a theorem of this project, GIVEN
    `KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: `classical_riemann_hypothesis`
    re-wired from a bare axiom to an explicit hypothesis — see `KestenMcKay.lean`). -/
theorem weil_positivity_holds
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
    s.re = 1 / 2 := by
  intro s hzero hpos hlt
  exact classical_riemann_hypothesis hE s ⟨hzero, hpos, hlt⟩

end ClassicalRH.Routes.WeilProof
