-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.deriv_smoothTransition_le_two
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_deriv_smoothTransition_le_two
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GhostDigamma

section
open MeasureTheory Real

/-- **`S' ≤ 2`** for Mathlib's smooth transition `S`. With `u = x(1-x)`, `S' ≤ 1/(1-2u) ≤ 2`
(via `cosh d ≥ 1 + d²/2`). -/
@[blueprint "thm:rh-ghostdigamma-deriv-smoothtransition-le-two"]
lemma deriv_smoothTransition_le_two (x : ℝ) : deriv Real.smoothTransition x ≤ 2 := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_deriv_smoothTransition_le_two.solution

end

end RH.GhostDigamma
