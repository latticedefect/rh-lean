-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.Oct.mul_conj_self
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_Oct_mul_conj_self
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians.Oct

section
open Matrix
variable {R : Type*} [CommRing R]

/-- `mul x (conj x) = ⟨normSq x, 0, 0, 0, 0, 0, 0, 0⟩` for `x : Oct R`. -/
@[blueprint "thm:rh-connect-octavians-oct-mul-conj-self"]
theorem mul_conj_self (x : Oct R) : mul x (conj x) = ⟨normSq x, 0, 0, 0, 0, 0, 0, 0⟩ := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_Oct_mul_conj_self.solution

end

end RH.Connect.Octavians.Oct
