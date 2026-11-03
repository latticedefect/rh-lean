import Vendor.FLT.Definitions.Def_AlgebraicCurve_FrobeniusEndo
import Vendor.FLT.Definitions.Def_AlgebraicCurve_FrobeniusEndoPic0
import P2M.Util
import Vendor.P2M.Sol.S_P2M_Dup_AlgebraicCurve_IsFrobeniusEndo_ramificationIndexAlong_eq

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem P2M.Dup.AlgebraicCurve.IsFrobeniusEndo.ramificationIndexAlong_eq {K F : Type*} [Field K] [Field F] [Algebra K F] {φ : F →ₐ[K] F} {ℓ : ℕ} (h : AlgebraicCurve.IsFrobeniusEndo ℓ φ) (hℓ : ℓ ≠ 0) (w : AlgebraicCurve.Place K F) : AlgebraicCurve.Place.ramificationIndexAlong φ w = ℓ := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_IsFrobeniusEndo_ramificationIndexAlong_eq.solution
