-- GENERATED statement from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167) :: RH.Thesis.PackingMass.massDiv167
-- (intake copy intake/raw/plans_2026-11-01/packing/MassFormula.lean; laid out at the pin as module Plans.Nov01.MassFormula = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMass_massDiv167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.PackingMass

section
open Matrix

/-- `∑ i, mass167 i / 12 = (167 - 1) / 24` in `ℚ`. -/
@[blueprint "thm:thesis-packingmass-massdiv167"]
theorem massDiv167 :
    ∑ i, (RH.Thesis.Ramanujan167.mass167 i : ℚ) / 12 = ((167 : ℚ) - 1) / 24 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMass_massDiv167.solution

end

end RH.Thesis.PackingMass
