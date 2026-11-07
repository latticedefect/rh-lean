-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Ladder.chebA_eq_zero_iff
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Ladder_chebA_eq_zero_iff
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.HornWick.Ladder

section
open scoped Real
open Real

/-- For r > 0, d = r², t = 2r cos θ and 0 < θ < π, chebA t d n = 0 iff there is an integer k with kπ = nθ. -/
@[blueprint "thm:rh-hornwick-ladder-cheba-eq-zero-iff"]
theorem chebA_eq_zero_iff {t d r θ : ℝ} (hr : 0 < r) (hd : d = r ^ 2) (ht : t = 2 * r * Real.cos θ)
    (h0 : 0 < θ) (h1 : θ < π) (n : ℕ) :
    chebA t d n = 0 ↔ ∃ k : ℤ, (k : ℝ) * π = n * θ := by p2m_exact_reverting @P2MW.S_RH_HornWick_Ladder_chebA_eq_zero_iff.solution

end

end RH.HornWick.Ladder
