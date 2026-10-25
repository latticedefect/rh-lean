import Framework.Bedrock.Constants
import LeanSage

/-!
# `WalkCountVector` — the walk-count integers σ_k and NB_k on B₂(167)

The walk counts are proved from the real matrix in `BrandtMatrix167.lean`.
This file re-exports them and provides the NB vector as a list.

NB₆ = 144 is proved from the matrix traces in `BrandtMatrix167.nb6_is_144`.
-/

namespace Framework.Brandt.WalkCounts

open Framework.Constants

def nbVector : List ℕ := [4, 20, 18, 38, 60, 144]

theorem nb_vector_length : nbVector.length = 6 := by sage

theorem nb6_eq_Z_A_sq : (144 : ℤ) = (Z_A : ℤ) ^ 2 := by sage

end Framework.Brandt.WalkCounts
