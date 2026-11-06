-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.agree_diverge
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_agree_diverge
import Definitions.Def_RH_Lattice_ThermoTower
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix

/-- The divisor-sum sequence agrees with the orbit at k = 0, 1 and differs at k = 2, 3. -/
@[blueprint "thm:thermo47-agree-diverge"]
theorem agree_diverge :
    (sigTwo 0 : ℤ) = orb 0 ∧ (sigTwo 1 : ℤ) = orb 1 ∧ (sigTwo 2 : ℤ) ≠ orb 2 ∧ (sigTwo 3 : ℤ) ≠ orb 3 := by p2m_exact_reverting @P2MW.S_Thermo47_agree_diverge.solution

end

end Thermo47
