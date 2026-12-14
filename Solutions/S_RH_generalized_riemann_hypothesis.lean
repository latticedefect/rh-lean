-- DAG composition, not generated from a source: the second root closed by grh-compact's `New.grh` (Tom 2026-12-14:
-- "Yes, close it"). `New.grh` is Alpöge's GRH proof as rewritten in grh-compact (lsernau/grh-lean @72fead1), ported whole
-- into the tree at `Ports/GrhCompact` (lean_lib GrhCompact, 795/795 modules built, standard axioms;
-- intake/raw/plans_2026-12-14/grh_full_port/). Its type `DirichletLNonvanishingRightOfHalf` is the root's statement
-- exactly; the only content is that term.
import New.Main

namespace P2MW.S_RH_generalized_riemann_hypothesis

theorem solution : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  New.grh

end P2MW.S_RH_generalized_riemann_hypothesis
