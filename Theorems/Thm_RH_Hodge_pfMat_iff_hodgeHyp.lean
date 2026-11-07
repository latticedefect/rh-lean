-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.pfMat_iff_hodgeHyp
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_pfMat_iff_hodgeHyp
import Definitions.Def_RH_Tower_Hodge
import Definitions.Def_RH_ConnectWeil
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
open RH.ConnectWeil

/-- Given gram x phi *ᵥ x0 = poleVec phi, PFMat x phi holds iff HodgeHyp (negForm (gram x phi)) x0. Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrix on windows, for every n ≥ 2, implies RH) — photon-free positivity of the Weil Gram matrix is equivalent to the Hodge hypothesis. -/
@[blueprint "thm:rh-hodge-pfmat-iff-hodgehyp"]
theorem pfMat_iff_hodgeHyp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ) (φ : ι → ℝ → ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) :
    PFMat x φ ↔ HodgeHyp (negForm (gram x φ)) x₀ := by p2m_exact_reverting @P2MW.S_RH_Hodge_pfMat_iff_hodgeHyp.solution

end

end RH.Hodge
