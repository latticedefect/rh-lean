-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.ip_photon_right_re
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_ip_photon_right_re
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The real part of `⟪u, 𝟙⟫` is the photon coefficient of `u`. Proof path: the natural Hodge route; evaluates `brandtForm` against the photon, for the Hodge hypothesis of a Brandt level and the natural Hodge level built from it. -/
@[blueprint "thm:rh-naturalhodgewiring-ip-photon-right-re"]
lemma ip_photon_right_re (u : Fin B.H → ℂ) : (B.ip u (photon B.H)).re = pc B u := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_ip_photon_right_re.solution

end

end RH.NaturalHodgeWiring
