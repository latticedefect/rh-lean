-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean@01dd1d1 (whole file, lines 1-254: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMoments.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMoments.det_hankel_mem_cone_of_rh
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean; laid out at the pin as module Plans.Nov01.CasimirMoments = config preamble + lines 1-254 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CasimirMoments_det_hankel_mem_cone_of_rh
import Definitions.Def_RH_Thesis_CasimirMoments
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis
open Filter Topology

/-- **RH makes every Casimir Hankel determinant a nonnegative real.** -/
@[blueprint "thm:thesis-casimirmoments-det-hankel-mem-cone-of-rh"]
theorem det_hankel_mem_cone_of_rh (hRH : RH.Thesis.RiemannHypothesis) (C₀ : ℝ)
    (hC : C₀ < 0) (h : ℕ) : (hankel (moment C₀) h).det ∈ cone := by p2m_exact_reverting @P2MW.S_RH_Thesis_CasimirMoments_det_hankel_mem_cone_of_rh.solution

end

end RH.Thesis.CasimirMoments
