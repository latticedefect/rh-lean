-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.fermat_values
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_fermat_values
import Definitions.Def_RH_Lattice_ThermoTower
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix

/-- `fermatTwo 0..4 = 3, 5, 17, 257, 65537`. -/
@[blueprint "thm:thermo47-fermat-values"]
theorem fermat_values : fermatTwo 0 = 3 ∧ fermatTwo 1 = 5 ∧ fermatTwo 2 = 17 ∧ fermatTwo 3 = 257 ∧ fermatTwo 4 = 65537 := by p2m_exact_reverting @P2MW.S_Thermo47_fermat_values.solution

end

end Thermo47
