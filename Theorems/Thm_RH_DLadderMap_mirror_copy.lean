-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DLadderMap.lean@a3f53b2a (whole file; commit a3f53b2a, the D-ladder relabelling identities) :: RH.Plans.Hammer.DLadderMap.mirror_copy
-- (intake copy intake/raw/plans_2026-11-05/hammer/DLadderMap.lean; laid out at the pin as module Plans.Nov05.DLadderMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadderMap_mirror_copy
import Definitions.Def_RH_LineCount_DLadderMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.DLadderMap

section

/-- `mirror_copy` states `D - copy1 ρ = copy2 D (1 - ρ)` for every real `D` and complex `ρ`, where `copy1 ρ = 2ρ` and `copy2 D ρ = 2ρ + (D - 2)`. -/
@[blueprint "thm:rh-dladdermap-mirror-copy"]
theorem mirror_copy (D : ℝ) (ρ : ℂ) : (D : ℂ) - copy1 ρ = copy2 D (1 - ρ) := by p2m_exact_reverting @P2MW.S_RH_DLadderMap_mirror_copy.solution

end

end RH.DLadderMap
