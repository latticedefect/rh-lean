-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.hasSum_termK
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_hasSum_termK
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC

open RH.Thesis

@[blueprint "thm:thesis-cc-hassum-termk"]
lemma hasSum_termK (τ : ℝ) : HasSum (fun n : ℕ => termK n τ) (archKernel τ - archKernel 0) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_hasSum_termK.solution

end RH.Thesis.CC
