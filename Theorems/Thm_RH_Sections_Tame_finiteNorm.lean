-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.Tame.finiteNorm
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_Tame_finiteNorm
import Definitions.Def_U63_Sections
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- A tame function has finite norm in every strip `(a, b)` with `0 < a` and `b < 1`.
Proof path: places the sections and the ground state in the space where the density door's distance is measured. -/
@[blueprint "thm:rh-sections-tame-finitenorm"]
lemma Tame.finiteNorm {f : ℝ → ℝ} (hf : Tame f) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    FiniteNorm a b f := by p2m_exact_reverting @P2MW.S_RH_Sections_Tame_finiteNorm.solution

end

end RH.Sections
