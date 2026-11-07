-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Ladder.hyperbolic_not_torsion
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Ladder_hyperbolic_not_torsion
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.HornWick.Ladder

section
open scoped Real
open Real

/-- For `d > 0` and `2√d ≤ t`, `chebA t d (n+1) ≠ 0` for every `n`. -/
@[blueprint "thm:rh-hornwick-ladder-hyperbolic-not-torsion"]
theorem hyperbolic_not_torsion {t d : ℝ} (hd : 0 < d) (ht : 2 * Real.sqrt d ≤ t) (n : ℕ) :
    chebA t d (n + 1) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_HornWick_Ladder_hyperbolic_not_torsion.solution

end

end RH.HornWick.Ladder
