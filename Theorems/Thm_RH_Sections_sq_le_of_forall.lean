-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.sq_le_of_forall
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_sq_le_of_forall
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology
variable {a b σ : ℝ}

/-- If `X ≤ (t N + C/t)/2` for every `t > 0` then `X² ≤ C N` (the optimisation in `t` of Cauchy–Schwarz). -/
@[blueprint "thm:rh-sections-sq-le-of-forall"]
lemma sq_le_of_forall {X N C : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * N + t⁻¹ * C) / 2) : X ^ 2 ≤ C * N := by p2m_exact_reverting @P2MW.S_RH_Sections_sq_le_of_forall.solution

end

end RH.Sections
