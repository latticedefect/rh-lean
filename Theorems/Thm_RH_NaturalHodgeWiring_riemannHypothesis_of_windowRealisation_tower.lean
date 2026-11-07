-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_riemannHypothesis_of_windowRealisation_tower
import Definitions.Def_RH_NaturalHodgeWiring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
open RH.Thesis RH.NaturalHodge

/-- If a window realisation on a tower of Brandt levels exists, then `RiemannHypothesis` holds. Proof path: the natural Hodge route; the Hodge hypothesis of each Brandt level, the natural Hodge level built from it and the door `rh_of_natural`, applied to the single open input. -/
@[blueprint "thm:rh-naturalhodgewiring-riemannhypothesis-of-windowrealisation-tower"]
theorem riemannHypothesis_of_windowRealisation_tower (h : windowRealisation_tower_statement) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_riemannHypothesis_of_windowRealisation_tower.solution

end

end RH.NaturalHodgeWiring
