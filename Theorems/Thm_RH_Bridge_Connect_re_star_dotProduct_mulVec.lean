-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/Connect.lean@fadf030c (whole file; commit fadf030c, kappa<=1 => real index<=1 => photon-free span positivity) :: RH.Bridge.Connect.re_star_dotProduct_mulVec
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/Connect.lean; laid out at the pin as module Plans.Nov01.BridgeConnect = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Connect_re_star_dotProduct_mulVec
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Bridge.Connect

section
open Matrix

/-- For a real matrix M and z : ι → ℂ, Re(z̄ᵀ M z) = xᵀ M x + yᵀ M y where x = Re z and y = Im z; M need not be symmetric. Proof path: riemannHypothesis_of_matrices (photon-free positivity of the Weil Gram matrices at every level n ≥ 2 implies RH) and widen_core — the passage from a complex Hermitian form with no negative plane to real index at most 1, hence photon-free span positivity of the Weil Gram matrix. -/
@[blueprint "thm:rh-bridge-connect-re-star-dotproduct-mulvec"]
lemma re_star_dotProduct_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    (star z ⬝ᵥ (M.map (↑) *ᵥ z)).re =
      (fun i => (z i).re) ⬝ᵥ (M *ᵥ fun i => (z i).re) +
        (fun i => (z i).im) ⬝ᵥ (M *ᵥ fun i => (z i).im) := by p2m_exact_reverting @P2MW.S_RH_Bridge_Connect_re_star_dotProduct_mulVec.solution

end

end RH.Bridge.Connect
