-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.Aq_bump_le
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_Aq_bump_le
import Definitions.Def_RH_GhostDigamma
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil
open scoped FourierTransform

/-- **`Aq x u ≤ -0.0575` for the bump `u`, at every cut `x`.** -/
@[blueprint "thm:rh-ghostdigamma-aq-bump-le"]
theorem Aq_bump_le (x : ℝ) : Aq x bump ≤ -0.0575 := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_Aq_bump_le.solution

end

end RH.GhostDigamma
