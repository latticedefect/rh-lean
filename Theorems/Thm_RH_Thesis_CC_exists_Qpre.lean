-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.exists_Qpre
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_exists_Qpre
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC

open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real
variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}

/-- **Every photon-free window is `Q h` for a window `h` of the same level**:
`g = h/4 − h''` with `IsWindow x h` (CC §3 Lemma 3 in our coordinates; `Q = −d²/dw² + ¼`). -/
@[blueprint "thm:thesis-cc-exists-qpre"]
theorem exists_Qpre {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    ∃ h : ℝ → ℝ, IsWindow x h ∧ ∀ w, g w = h w / 4 - deriv (deriv h) w := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_exists_Qpre.solution

end RH.Thesis.CC
