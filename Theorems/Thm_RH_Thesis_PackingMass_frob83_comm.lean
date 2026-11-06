-- GENERATED statement from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167) :: RH.Thesis.PackingMass.frob83_comm
-- (intake copy intake/raw/plans_2026-11-01/packing/MassFormula.lean; laid out at the pin as module Plans.Nov01.MassFormula = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMass_frob83_comm
import Definitions.Def_RH_Lattice_MassFormula
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Thesis.PackingMass

section
open Matrix

/-- `brandt83.submatrix frob83 frob83 = brandt83`. -/
@[blueprint "thm:thesis-packingmass-frob83-comm"]
theorem frob83_comm : brandt83.submatrix frob83 frob83 = brandt83 := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMass_frob83_comm.solution

end

end RH.Thesis.PackingMass
