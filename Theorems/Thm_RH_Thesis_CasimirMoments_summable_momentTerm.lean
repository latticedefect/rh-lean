-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean@01dd1d1 (whole file, lines 1-254: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMoments.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMoments.summable_momentTerm
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean; laid out at the pin as module Plans.Nov01.CasimirMoments = config preamble + lines 1-254 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CasimirMoments_summable_momentTerm
import Definitions.Def_RH_Thesis_CasimirMoments
import Definitions.Def_RH_Thesis_Hadamard
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi

@[blueprint "thm:thesis-casimirmoments-summable-momentterm"]
theorem summable_momentTerm (C₀ : ℝ) (hC : C₀ < 0) (k : ℕ) :
    Summable (momentTerm C₀ k) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CasimirMoments_summable_momentTerm.solution

end

end RH.Thesis.CasimirMoments
