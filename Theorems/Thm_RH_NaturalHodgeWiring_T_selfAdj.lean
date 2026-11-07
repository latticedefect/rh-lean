-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.T_selfAdj
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_T_selfAdj
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- Every Brandt matrix is self-adjoint for the Eichler inner product. Proof path: the natural Hodge route; the self-adjointness input of the natural Hodge level. -/
@[blueprint "thm:rh-naturalhodgewiring-t-selfadj"]
lemma T_selfAdj (n : ℕ) (u v : Fin B.H → ℂ) : B.ip (B.T n *ᵥ u) v = B.ip u (B.T n *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_T_selfAdj.solution

end

end RH.NaturalHodgeWiring
