import MixedCellIdentities
import OriginalMellinRH

/-!
V251 bridge: T1 read on the unchanged interface objects of
formal/modern/OriginalMellinRH.lean. The left side of T1 is exactly
`Generations.psum (Generations.twist (Generations.vonM - 1) s) Y`,
the compensated twisted prime sum `Σ_{1 ≤ k ≤ ⌊Y⌋₊} (Λ k - 1) k^(-s)`.
A finite identity only; no estimate and no RH node.
-/

open Finset

namespace DesertTargetAudit.V251

/-- The interface sum `psum (twist (vonM - 1) s) Y` is the left side of T1. -/
theorem psum_twist_vonM_sub_one_eq (s : ℂ) (Y : ℝ) :
    Generations.psum (Generations.twist (Generations.vonM - 1) s) Y =
      ∑ k ∈ Icc 1 ⌊Y⌋₊, ((ArithmeticFunction.vonMangoldt k : ℂ) - 1) * w s k := by
  rfl

/-- **T1 on the interface objects.** -/
theorem psum_mixedCell_split (s : ℂ) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) :
    Generations.psum (Generations.twist (Generations.vonM - 1) s) Y =
      R M Y s + PP M Y s + B M Y s := by
  rw [psum_twist_vonM_sub_one_eq]
  exact mixedCell_split s M hM Y

end DesertTargetAudit.V251
