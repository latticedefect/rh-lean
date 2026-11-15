-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.toep2_det
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_toep2_det
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs

namespace RH.PhotonRow

section
open Complex

open Matrix in
/-- **The 2 × 2 Toeplitz section of the normalised Hecke symbol:** for `p > 0`, the matrix
`[[1, a/(2√p)], [a/(2√p), 1]]` has determinant `1 − a²/(4p)`.
Proof path: the size-2 test of the Toeplitz picture, which separates the band `|a| ≤ 2√p` from the photon. -/
@[blueprint "thm:rh-photonrow-toep2-det"]
theorem toep2_det {p : ℝ} (hp : 0 < p) (a : ℝ) :
    (!![1, a / (2 * √p); a / (2 * √p), 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 - a ^ 2 / (4 * p) := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_toep2_det.solution

end

end RH.PhotonRow
