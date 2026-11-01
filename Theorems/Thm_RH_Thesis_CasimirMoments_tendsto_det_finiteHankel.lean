-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean@01dd1d1 (whole file, lines 1-254: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMoments.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMoments.tendsto_det_finiteHankel
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean; laid out at the pin as module Plans.Nov01.CasimirMoments = config preamble + lines 1-254 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CasimirMoments_tendsto_det_finiteHankel
import Definitions.Def_RH_Thesis_CasimirMoments
import Definitions.Def_RH_Thesis_Hadamard
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi
open Filter Topology

/-- The Hankel determinants of the truncated moments converge to the full one. -/
@[blueprint "thm:thesis-casimirmoments-tendsto-det-finitehankel"]
theorem tendsto_det_finiteHankel (C₀ : ℝ) (hC : C₀ < 0) (h : ℕ) :
    Tendsto (fun S : Finset XiZeros => (hankel (finiteMoment C₀ S) h).det) atTop
      (𝓝 (hankel (moment C₀) h).det) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CasimirMoments_tendsto_det_finiteHankel.solution

end

end RH.Thesis.CasimirMoments
