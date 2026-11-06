-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.sigTwo_values
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_sigTwo_values
import Definitions.Def_RH_Lattice_ThermoTower
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix

/-- `sigTwo 0 = 3`, `sigTwo 1 = 7`, `sigTwo 2 = 31`, `sigTwo 3 = 511`, `sigTwo 4 = 131071`. -/
@[blueprint "thm:thermo47-sigtwo-values"]
theorem sigTwo_values : sigTwo 0 = 3 ∧ sigTwo 1 = 7 ∧ sigTwo 2 = 31 ∧ sigTwo 3 = 511 ∧ sigTwo 4 = 131071 := by p2m_exact_reverting @P2MW.S_Thermo47_sigTwo_values.solution

end

end Thermo47
