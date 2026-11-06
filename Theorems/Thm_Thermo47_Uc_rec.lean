-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower) :: Thermo47.Uc_rec
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Tower.lean; laid out at the pin as module Plans.Oct31.ThermoTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_Uc_rec
import Definitions.Def_RH_Lattice_ThermoTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace Thermo47

section
open Polynomial Matrix
variable {R : Type*} [CommRing R]

/-- `Uc a n (m + 2) = a * Uc a n (m + 1) - n * Uc a n m`. -/
@[blueprint "thm:thermo47-uc-rec"]
theorem Uc_rec (a n : R) (m : ℕ) : Uc a n (m + 2) = a * Uc a n (m + 1) - n * Uc a n m := by p2m_exact_reverting @P2MW.S_Thermo47_Uc_rec.solution

end

end Thermo47
