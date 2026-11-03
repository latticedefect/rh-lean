import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_PlacesOverDVR
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Place_eq_ord_of_addHom_of_nonneg_iff

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.Place.eq_ord_of_addHom_of_nonneg_iff {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F) (φ : F → ℤ) (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y) (hone : ∃ t, t ≠ 0 ∧ φ t = 1) (hiff : ∀ x, x ≠ 0 → (0 ≤ φ x ↔ x ∈ w.toValuationSubring)) {x : F} (hx : x ≠ 0) : φ x = w.ord x := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Place_eq_ord_of_addHom_of_nonneg_iff.solution
