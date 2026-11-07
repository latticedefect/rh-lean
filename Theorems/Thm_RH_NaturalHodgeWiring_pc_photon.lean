-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.pc_photon
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_pc_photon
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The photon coefficient of the all-ones vector is the mass. Proof path: the natural Hodge route; evaluates `brandtForm` on the photon, for the Hodge hypothesis of a Brandt level and the natural Hodge level built from it. -/
@[blueprint "thm:rh-naturalhodgewiring-pc-photon"]
lemma pc_photon : pc B (photon B.H) = B.mass := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_pc_photon.solution

end

end RH.NaturalHodgeWiring
