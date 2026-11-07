-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.pen_photon_right
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_pen_photon_right
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- At a prime `ℓ` prime to the level, `pen ℓ u 𝟙 = -(ℓ - 1)² ⟪u, 𝟙⟫`. Proof path: the natural Hodge route; identifies orthogonality to the photon for the pencil form of a Brandt level. -/
@[blueprint "thm:rh-naturalhodgewiring-pen-photon-right"]
lemma pen_photon_right (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ) :
    B.pen ℓ u (photon B.H) = -(((ℓ : ℂ) - 1) ^ 2) * B.ip u (photon B.H) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_pen_photon_right.solution

end

end RH.NaturalHodgeWiring
