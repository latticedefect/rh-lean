-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.eig_eq_of_smul
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_eig_eq_of_smul
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Rank16Holonomy

section

/-- If `f = c • v` with `c ≠ 0`, `v 0 ≠ 0`, `M v = μ v` and `M f = ν f`, then `ν = μ`: an eigenvalue is read off a
nonzero coordinate. Used by `eigen_cases` to transport `CLSpectrum` to an eigenvector. -/
@[blueprint "thm:rh-rank16holonomy-eig-eq-of-smul"]
theorem eig_eq_of_smul {M : Matrix (Fin 2) (Fin 2) ℚ} {v f : Fin 2 → ℚ} {c μ ν : ℚ} (hf : f = c • v)
    (hv0 : v 0 ≠ 0) (hc : c ≠ 0) (hM : M.mulVec v = μ • v) (hMf : M.mulVec f = ν • f) : ν = μ := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_eig_eq_of_smul.solution

end

end RH.Rank16Holonomy
