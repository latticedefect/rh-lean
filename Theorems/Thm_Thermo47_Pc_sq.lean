-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.Pc_sq
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_Pc_sq
import Definitions.Def_RH_Lattice_ThermoTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix
variable {R : Type*} [CommRing R]

/-- $P_e^2=P_{2e}+2n^e$. -/
@[blueprint "thm:thermo47-pc-sq"]
theorem Pc_sq (a n : R) (e : ℕ) : Pc a n e * Pc a n e = Pc a n (2 * e) + 2 * n ^ e := by p2m_exact_reverting @P2MW.S_Thermo47_Pc_sq.solution

end

end Thermo47
