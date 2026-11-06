-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DLadderMap.lean@a3f53b2a (whole file; commit a3f53b2a, the D-ladder relabelling identities) :: RH.Plans.Hammer.DLadderMap.offset_rung_invariant
-- (intake copy intake/raw/plans_2026-11-05/hammer/DLadderMap.lean; laid out at the pin as module Plans.Nov05.DLadderMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadderMap_offset_rung_invariant
import Definitions.Def_RH_LineCount_DLadderMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.DLadderMap

section

/-- `offset_rung_invariant` states `(copy1 ρ).re - D/2 = (2*ρ.re - 1) + (1 - D/2)`. -/
@[blueprint "thm:rh-dladdermap-offset-rung-invariant"]
theorem offset_rung_invariant (D : ℝ) (ρ : ℂ) :
    (copy1 ρ).re - D / 2 = (2 * ρ.re - 1) + (1 - D / 2) := by p2m_exact_reverting @P2MW.S_RH_DLadderMap_offset_rung_invariant.solution

end

end RH.DLadderMap
