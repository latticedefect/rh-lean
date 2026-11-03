import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula
noncomputable section
namespace ConnesGreen
noncomputable def positiveGammaCutoff : ℝ := 2 * Real.exp (6 + |Real.log Real.pi|)

noncomputable def smallSupportCost : ℝ :=
  (Zeta23.EF.gammaBracket positiveGammaCutoff - Zeta23.EF.gammaBracket 0) *
    (2 * positiveGammaCutoff / Real.pi) + 4 * Real.exp 1

noncomputable def positiveSupportRadius : ℝ :=
  min (Real.log 2 / 2) (min 1 (1 / (2 * smallSupportCost)))

end ConnesGreen
