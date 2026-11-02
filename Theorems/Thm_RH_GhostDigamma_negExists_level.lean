-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.negExists_level
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_negExists_level
import Definitions.Def_RH_GhostDigamma
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil
open scoped FourierTransform

/-- **The ghost's open digamma estimate, closed: a negative vector at every Door 1 level.** For `n ≥ 2`, the bump
window `u(w) = S(4(1/2 - w)) S(4(1/2 + w))` (`S` = Mathlib's `Real.smoothTransition`) is a level-`(n+1)` window with
`Aq n u < 0` (indeed `≤ -0.0575`). Same statement as `RH.Ghost.negExists_level` in `doors/ghost/Ghost.lean`. -/
@[blueprint "thm:rh-ghostdigamma-negexists-level"]
theorem negExists_level {n : ℕ} (hn : 2 ≤ n) : NegExists (n : ℝ) ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_negExists_level.solution

end

end RH.GhostDigamma
