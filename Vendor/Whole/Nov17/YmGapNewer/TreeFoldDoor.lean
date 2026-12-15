-- MOVED from intake/raw/plans_2026-11-17/ym_gap_newer/TreeFoldDoor.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov17.YmGapNewer.GoldenTree
import Theorems.Thm_RH_Window_zeta_ne_zero_of_golden_fold

/-!
# The golden tree's internal map in the sealed golden-fold door (rh-lean, 2026-11-17)

The one composition of this folder's results with a sealed door. `YangMills.GoldenTree.golden_fold` (copied from
ym_gap) writes the tree's reflected form as physical minus internal, with the internal map `internal goldenWeight`
(multiplication by `√(φ⁻²)`) contracting by exactly `φ⁻¹`. The sealed `RH.Window.zeta_ne_zero_of_golden_fold` asks for
a map `K` contracting by `φ⁻¹` (its `hK`) and for the split of `ζ`'s Weil form (its `hW`). The internal map supplies
`hK`; `hW` stays the open input. With this `K` it reads `weilForm x g = φ⁻¹ ‖A x g‖²` on every window of every level,
so it gives `0 ≤ weilForm x g` there; the converse (Weil positivity gives such an `A`) is the sealed
`RH.GoldenFold.golden_fold_hyps_of_nonneg` with `K = 0`, and with this `K` it would take `A x g = √(φ · weilForm x g)`
(not written here). The open input is Weil positivity at every level, of RH's strength.
-/

namespace RH.YMGapNewer

open YangMills.GoldenTree

/-- The golden tree's internal map contracts by `φ⁻¹`: the `hK` of the sealed golden-fold door. On the proof path: it
fills the contraction slot of `RH.Window.zeta_ne_zero_of_golden_fold` (the golden fold route). -/
theorem tree_internal_contracts (v : ℂ) : ‖internal goldenWeight v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖ := by
  rw [norm_internal, sqrt_goldenWeight]

/-- If the Weil form of `ζ` at every level `x > 1` is, on its windows, the golden tree's fold of some complex amplitude
`A x g` (physical minus internal, the internal map of the golden tree kernel), then `ζ` has no zero right of `1/2`.
On the proof path: the sealed golden-fold door with its contraction supplied by the golden tree; the open input `hW` is
the Weil form's positivity at every level. -/
theorem zeta_ne_zero_of_tree_fold (A : ℝ → (ℝ → ℝ) → ℂ)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
      RH.Thesis.weilForm x g = ‖A x g‖ ^ 2 - ‖internal goldenWeight (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  RH.Window.zeta_ne_zero_of_golden_fold ℂ ℂ A (fun _ v => internal goldenWeight v)
    (fun _ _ v => tree_internal_contracts v) hW

end RH.YMGapNewer

#print axioms RH.YMGapNewer.tree_internal_contracts
#print axioms RH.YMGapNewer.zeta_ne_zero_of_tree_fold
