-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.power_sums
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_power_sums
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-- Power sums of nonnegative numbers: `Σx² ≤ (Σx)²`, `Σx³ ≤ (Σx)(Σx²)`, and
`3(Σx)(Σx²) ≤ (Σx)³ + 2Σx³`. -/
@[blueprint "thm:yangmills-kerrorbits-power-sums"]
lemma power_sums {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i ∧ 0 ≤ ∑ i ∈ s, f i ^ 2 ∧
      ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 ∧
      ∑ i ∈ s, f i ^ 3 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ 2 ∧
      3 * ((∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 3 + 2 * ∑ i ∈ s, f i ^ 3 := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_power_sums.solution

end

end YangMills.KerrOrbits
