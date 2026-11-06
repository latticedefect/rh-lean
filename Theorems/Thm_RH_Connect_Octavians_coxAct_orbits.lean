-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots) :: RH.Connect.Octavians.coxAct_orbits
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/Octavians.lean; laid out at the pin as module Plans.Nov01.Octavians = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_Octavians_coxAct_orbits
import Definitions.Def_RH_Lattice_Octavians
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.Octavians

section
open Matrix

/-- Every unit octavian has Coxeter orbit of size exactly 30. -/
@[blueprint "thm:rh-connect-octavians-coxact-orbits"]
theorem coxAct_orbits : ∀ u ∈ Omega,
    (coxE8 ^ 30) *ᵥ coords u = coords u ∧ (coxE8 ^ 6) *ᵥ coords u ≠ coords u ∧ (coxE8 ^ 10) *ᵥ coords u ≠ coords u ∧
      (coxE8 ^ 15) *ᵥ coords u ≠ coords u := by p2m_exact_reverting @P2MW.S_RH_Connect_Octavians_coxAct_orbits.solution

end

end RH.Connect.Octavians
