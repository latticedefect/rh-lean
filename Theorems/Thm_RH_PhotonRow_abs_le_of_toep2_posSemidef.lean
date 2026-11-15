-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean@b706eb3c (whole file; commit b706eb3c, plans 2026-11-08/connes quadratic: PhotonRow) :: RH.PhotonRow.abs_le_of_toep2_posSemidef
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean; laid out at the pin as module Plans.Nov08.ConnesQuadPhotonRow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRow_abs_le_of_toep2_posSemidef
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Defs

namespace RH.PhotonRow

section
open Complex

open Matrix in
/-- **Positive semidefinite at size 2 forces the Ramanujan bound:** for `p > 0`, if
`[[1, a/(2√p)], [a/(2√p), 1]]` is positive semidefinite then `|a| ≤ 2√p`.
Proof path: an eigenvalue strictly between `2√p` and `p + 1`, or the photon `p + 1`, already fails at size 2. -/
@[blueprint "thm:rh-photonrow-abs-le-of-toep2-possemidef"]
theorem abs_le_of_toep2_posSemidef {p : ℝ} (hp : 0 < p) (a : ℝ)
    (h : (!![1, a / (2 * √p); a / (2 * √p), 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    |a| ≤ 2 * √p := by p2m_exact_reverting @P2MW.S_RH_PhotonRow_abs_le_of_toep2_posSemidef.solution

end

end RH.PhotonRow
