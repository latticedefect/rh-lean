-- GENERATED statement from intake/raw/plans_2026-11-01/packing/MassFormula.lean@3fa75e06 (whole file; commit 3fa75e06, Eichler mass formula at 41/83/167) :: RH.Thesis.PackingMass.selfAdjoint83
-- (intake copy intake/raw/plans_2026-11-01/packing/MassFormula.lean; laid out at the pin as module Plans.Nov01.MassFormula = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMass_selfAdjoint83
import Definitions.Def_RH_Lattice_MassFormula
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.PackingMass

section
open Matrix

/-- `diagonal mass83 * brandt83` equals its transpose. -/
@[blueprint "thm:thesis-packingmass-selfadjoint83"]
theorem selfAdjoint83 : diagonal mass83 * brandt83 = (diagonal mass83 * brandt83)ᵀ := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMass_selfAdjoint83.solution

end

end RH.Thesis.PackingMass
