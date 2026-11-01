-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.tendstoLocallyUniformly_H
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_tendstoLocallyUniformly_H
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- Joint continuity gives locally uniform convergence of the flow along any `t_k → 0`. -/
@[blueprint "thm:thesis-polya-tendstolocallyuniformly-h"]
theorem tendstoLocallyUniformly_H {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun k z => H (t k) z) (H 0) atTop := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_tendstoLocallyUniformly_H.solution

end

end RH.Thesis.Polya
