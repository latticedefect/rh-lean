-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.pencilLevel_hodgeHyp
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_pencilLevel_hodgeHyp
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- On the real vectors of the Brandt module at a prime `ℓ` prime to the level, `penForm B ℓ D 𝟙 = 0` implies `penForm B ℓ D D ≤ 0`. Proof path: the natural Hodge route; the Hodge hypothesis of the pencil form of a Brandt level, from the cusp positivity of the pencil. -/
@[blueprint "thm:rh-naturalhodgewiring-pencillevel-hodgehyp"]
theorem pencilLevel_hodgeHyp (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    RH.WeilCS.HodgeHyp (penForm B ℓ) (fun _ => (1 : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_pencilLevel_hodgeHyp.solution

end

end RH.NaturalHodgeWiring
