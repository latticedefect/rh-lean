-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.Pc_prod
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_Pc_prod
import Definitions.Def_RH_Lattice_ThermoTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix
variable {R : Type*} [CommRing R]

/-- $P_jP_{j+k}=P_{2j+k}+n^jP_k$ in any commutative ring. -/
@[blueprint "thm:thermo47-pc-prod"]
theorem Pc_prod (a n : R) : ∀ j k : ℕ, Pc a n j * Pc a n (j + k) = Pc a n (2 * j + k) + n ^ j * Pc a n k := by p2m_exact_reverting @P2MW.S_Thermo47_Pc_prod.solution

end

end Thermo47
