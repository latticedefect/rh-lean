-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.lucas_binet
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_lucas_binet
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real

/-- The n-th Lucas number equals $\varphi^n+\psi^n$. -/
@[blueprint "thm:thermo47-lucas-binet"]
theorem lucas_binet (n : ℕ) :
    (lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by p2m_exact_reverting @P2MW.S_Thermo47_lucas_binet.solution

end

end Thermo47
