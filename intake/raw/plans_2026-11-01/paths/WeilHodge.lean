import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# The answer: RH is the Hodge index theorem for the Weil form (2026-11-01)
Tom: "okay do hodge index for the weil form you don't need the whole proof just the answer".

Weil proved RH for curves from the Hodge index theorem on `C × C`: the intersection form is negative on the classes
orthogonal to the ample (horizontal + vertical) class. Here the Weil form plays the intersection form, with the sign
flipped (`B = −weilForm x`), and the photon (the pole moment, `cosh(w/2)`) plays the ample class: the pole-free windows are
the photon-orthogonal classes. `WeilHodgeIndex` says: at every support, no photon-orthogonal class has positive `B`-square.

* `weilHodgeIndex_iff_photonFree`: that is exactly the sealed photon-free positivity.
* `rh_iff_weilHodgeIndex`: **Mathlib's `RiemannHypothesis` ⟺ the Hodge index theorem for the Weil form**, through the sealed
  hub (`RH.Hub.leaf_iff_photonFree`, `RH.Hub.leaf_iff_mathlibRH`).
The finite-span matrix form (Hodge's hypothesis for `B = −A₀` with the photon direction as `H`, one exceptional direction,
definite complement) is `intake/raw/plans_2026-11-01/hodge/Hodge.lean` (`pfSpan_iff_hodgeHyp`, `hodgeHyp_iff_index_le_one`).
This is the exact statement of what must be proved; it is not asserted (that would be RH itself).
-/

namespace RH.Paths.WeilHodge

open RH.Thesis

/-- **Hodge index for the Weil form, photon as the ample class:** at every support `x > 1`, the form `B = −W_x` has no positive
square on the photon-orthogonal (pole-free) windows. -/
def WeilHodgeIndex : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ¬ (0 < -(weilForm x g))

theorem weilHodgeIndex_iff_photonFree : WeilHodgeIndex ↔ PhotonFree.PhotonFreePositivity := by
  unfold WeilHodgeIndex PhotonFree.PhotonFreePositivity
  simp only [not_lt, neg_nonpos]

/-- **The answer.** RH holds exactly when the Weil form satisfies the Hodge index theorem with the photon as ample class. -/
theorem rh_iff_weilHodgeIndex : _root_.RiemannHypothesis ↔ WeilHodgeIndex := by
  rw [weilHodgeIndex_iff_photonFree, ← RH.Hub.leaf_iff_photonFree, RH.Hub.leaf_iff_mathlibRH]

end RH.Paths.WeilHodge
