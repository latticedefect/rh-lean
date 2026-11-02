import Definitions.Def_AlgebraicCurve_FrobeniusEndo
import Definitions.Def_AlgebraicCurve_FrobeniusEndoPic0

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem P2M.Dup.AlgebraicCurve.IsFrobeniusEndo.restrictAlong_injective {K F : Type*} [Field K] [Field F] [Algebra K F] {φ : F →ₐ[K] F} {ℓ : ℕ} (h : AlgebraicCurve.IsFrobeniusEndo ℓ φ) (hℓ : ℓ ≠ 0) (hφ : φ.IsIntegral) : Function.Injective (AlgebraicCurve.Place.restrictAlong φ hφ) := by sorry
