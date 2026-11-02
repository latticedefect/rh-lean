-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.ArchLogSharp.uv_dominance_sharp
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean; laid out at the pin as module Plans.Nov02.ArchLogSharp = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_ArchLogSharp_uv_dominance_sharp
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Plans.DigammaFix.ArchLogSharp

section
open Filter Topology

/-- **Sharp UV dominance** (the swap for `Bet.lean`'s `S1_uv_dominance`): if `|P| <= S` then
`tau >= 2 pi exp(1 + 2S)` forces `2P <= archKernel tau`. The old cut was `2 exp(10.78 + 4S)`. -/
@[blueprint "thm:rh-plans-digammafix-archlogsharp-uv-dominance-sharp"]
theorem uv_dominance_sharp {S P τ : ℝ} (hS : 0 ≤ S) (hP : |P| ≤ S)
    (hτ : 2 * Real.pi * Real.exp (1 + 2 * S) ≤ τ) : 2 * P ≤ RH.Thesis.archKernel τ := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_ArchLogSharp_uv_dominance_sharp.solution

end

end RH.Plans.DigammaFix.ArchLogSharp
