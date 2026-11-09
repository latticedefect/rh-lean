-- VENDORED from intake/raw/plans_2026-11-01/paths/WeilHodge.lean@aff427f0 (whole file; commit aff427f0, RH as the Hodge-index form of photon-free positivity): the module laid out at Gate A as Plans.Nov01.WeilHodge, minus the
-- declarations frozen in ['Def_RH_Paths_WeilHodge'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit51. Do not edit; regenerate.
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Definitions.Def_RH_Paths_WeilHodge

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




theorem weilHodgeIndex_iff_photonFree_vendored : WeilHodgeIndex ↔ PhotonFree.PhotonFreePositivity := by
  unfold WeilHodgeIndex PhotonFree.PhotonFreePositivity
  simp only [not_lt, neg_nonpos]

/-- **The answer.** RH holds exactly when the Weil form satisfies the Hodge index theorem with the photon as ample class. -/
theorem rh_iff_weilHodgeIndex_vendored : _root_.RiemannHypothesis ↔ WeilHodgeIndex := by
  rw [weilHodgeIndex_iff_photonFree_vendored, ← RH.Hub.leaf_iff_photonFree, RH.Hub.leaf_iff_mathlibRH]

end RH.Paths.WeilHodge
