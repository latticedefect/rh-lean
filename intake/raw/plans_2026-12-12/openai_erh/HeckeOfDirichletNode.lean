import Vendor.Whole.Dec12.OpenaiErh.ERHDoors

/-!
# The open node `heckeOfDirichlet`

`HeckeOfDirichlet` (defined in `ERHNodes`) is the Dirichlet–Hecke correspondence over `ℚ` in the form the door to
`DirichletCriticalLine` needs. The port does not supply it. In the tree the doors take it as a hypothesis
(`RH.OpenAIERH.dirichletCriticalLine_of_nodes`, `generalizedRH_of_nodes`); here it stays an open node, the one input of
that route to the GRH root's statement.
-/

namespace RH.OpenAIERH

/-- Open node: `HeckeOfDirichlet`, the Dirichlet–Hecke correspondence over `ℚ` in the form the door to
`DirichletCriticalLine` needs. -/
theorem heckeOfDirichlet : HeckeOfDirichlet := by sorry

/-- The GRH root's statement from the port's critical line and the open node. -/
theorem generalizedRH_of_node :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  generalizedRH_of_nodes heckeOfDirichlet

end RH.OpenAIERH
