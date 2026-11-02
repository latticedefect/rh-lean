-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.nine_sixteenths_le_integral_bump_sq
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_nine_sixteenths_le_integral_bump_sq
import Definitions.Def_RH_GhostDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis RH.ConnectWeil

/-- **`∫ u² ≥ 9/16`**: `u² ≥ 1` on `[-1/4, 1/4]`, `u² ≥ 1/4` on `[-3/8, 3/8]`. -/
@[blueprint "thm:rh-ghostdigamma-nine-sixteenths-le-integral-bump-sq"]
lemma nine_sixteenths_le_integral_bump_sq : (9 / 16 : ℝ) ≤ ∫ w, bump w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_nine_sixteenths_le_integral_bump_sq.solution

end

end RH.GhostDigamma
