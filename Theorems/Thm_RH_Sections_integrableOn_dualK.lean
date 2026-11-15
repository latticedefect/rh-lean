-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.integrableOn_dualK
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_integrableOn_dualK
import Definitions.Def_U63_Sections
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- The dual kernel is integrable on `(0, ∞)` when `a < σ < b`.
Proof path: the constant in the bound of Mellin evaluation by the norm. -/
@[blueprint "thm:rh-sections-integrableon-dualk"]
lemma integrableOn_dualK (ha : a < σ) (hb : σ < b) : IntegrableOn (dualK a b σ) (Ioi (0 : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_Sections_integrableOn_dualK.solution

end

end RH.Sections
