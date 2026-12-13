-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: EvenOddTrace) :: YangMills.EvenOddTrace.oddTr_eq
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean; laid out at the pin as module Plans.Nov17.EvenOddTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_EvenOddTrace_oddTr_eq
import Definitions.Def_U64_EvenOddTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **Sign.** The odd trace is half the sum of `λ_iⁿ λ_jⁿ` over ordered pairs `i ≠ j`. -/
@[blueprint "thm:yangmills-evenoddtrace-oddtr-eq"]
theorem oddTr_eq [DecidableEq ι] (n : ℕ) :
    oddTr S n = (∑ i, ∑ j ∈ univ.erase i, S.lam i ^ n * S.lam j ^ n) / 2 := by p2m_exact_reverting @P2MW.S_YangMills_EvenOddTrace_oddTr_eq.solution

end

end YangMills.EvenOddTrace
