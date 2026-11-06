-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.trace_square_eq_two_add_harmonic
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_trace_square_eq_two_add_harmonic
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- For natural `n` and `k`, `4 * cos (π * k / n) ^ 2 = 2 + 2 * cos (2 * π * k / n)`. -/
@[blueprint "thm:rh-goldendigamma-trace-square-eq-two-add-harmonic"]
theorem trace_square_eq_two_add_harmonic (n k : ℕ) :
    4 * Real.cos (π * k / n) ^ 2 = 2 + 2 * Real.cos (2 * π * k / n) := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_trace_square_eq_two_add_harmonic.solution

end

end RH.GoldenDigamma
