-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.integral_bump_deriv_sq_le
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_integral_bump_deriv_sq_le
import Definitions.Def_RH_GhostDigamma
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil

/-- **`∫ (u')² ≤ 16`.** On `w > 0`: `-8 ≤ u' ≤ 0`, so `(u')² ≤ -8u'`; `∫_{(0,∞)} -8u' = 8`; evenness doubles. -/
@[blueprint "thm:rh-ghostdigamma-integral-bump-deriv-sq-le"]
lemma integral_bump_deriv_sq_le : ∫ w, deriv bump w ^ 2 ≤ 16 := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_integral_bump_deriv_sq_le.solution

end

end RH.GhostDigamma
