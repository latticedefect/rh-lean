-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.FibreMap.sum_fibre
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_FibreMap_sum_fibre
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring.FibreMap

section
open RH.BrandtTower Matrix
variable {p : ℕ}
variable {B' B : BrandtTower p} (F : FibreMap B' B)

/-- A sum over the finer class set of a function pulled back along `pr`, weighted by `1/w'`, is `d` times the corresponding sum over the coarser class set weighted by `1/w`. Proof path: the natural Hodge route; the fibre-mass computation behind the scaling maps between levels. -/
@[blueprint "thm:rh-naturalhodgewiring-fibremap-sum-fibre"]
lemma sum_fibre (f : Fin B.H → ℂ) :
    ∑ j, f (F.pr j) * (((B'.weight j)⁻¹ : ℝ) : ℂ) = ((F.d : ℝ) : ℂ) * ∑ i, f i * (((B.weight i)⁻¹ : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_FibreMap_sum_fibre.solution

end

end RH.NaturalHodgeWiring.FibreMap
