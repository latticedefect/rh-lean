-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.triple_ratio
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_triple_ratio
import Definitions.Def_U64_KerrOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {x y : ℝ}

/-- **The tripling**: `Z(3N)/Z(N)³ = 1 − ¾ (a/M)²`. -/
@[blueprint "thm:yangmills-kerrorbits-triple-ratio"]
theorem triple_ratio (hx : 0 < x) (hy : 0 < y) :
    (x ^ 3 + y ^ 3) / (x + y) ^ 3 = 1 - 3 * spinSq x y / (4 * mass x y ^ 2) := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_triple_ratio.solution

end

end YangMills.KerrOrbits
