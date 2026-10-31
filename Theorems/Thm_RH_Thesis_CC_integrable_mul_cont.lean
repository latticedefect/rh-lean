-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.integrable_mul_cont
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_integrable_mul_cont
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC

open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real

@[blueprint "thm:thesis-cc-integrable-mul-cont"]
lemma integrable_mul_cont {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => g w * f w) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_integrable_mul_cont.solution

end RH.Thesis.CC
