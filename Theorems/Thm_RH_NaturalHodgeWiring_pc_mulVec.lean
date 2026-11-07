-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.pc_mulVec
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_pc_mulVec
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A matrix that is self-adjoint for the Eichler inner product and has photon eigenvalue `λ` multiplies the photon coefficient by `λ`. Proof path: the natural Hodge route; transports the photon structure through the Brandt matrices. -/
@[blueprint "thm:rh-naturalhodgewiring-pc-mulvec"]
lemma pc_mulVec (M : Matrix (Fin B.H) (Fin B.H) ℂ) (lam : ℝ)
    (hsa : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v))
    (hph : M *ᵥ photon B.H = (lam : ℂ) • photon B.H) (u : Fin B.H → ℂ) :
    pc B (M *ᵥ u) = lam * pc B u := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_pc_mulVec.solution

end

end RH.NaturalHodgeWiring
