-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.pfMat_iff_psdOn
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_pfMat_iff_psdOn
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_ConnectWeil
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- PFMat x φ holds iff the Gram matrix of φ at level x is positive semidefinite on the orthogonal complement of the pole vector. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the dilation of level-2 windows to level t and the translation of photon-free matrix positivity into positive semidefiniteness of the Gram matrix. -/
@[blueprint "thm:rh-flips-pfmat-iff-psdon"]
theorem pfMat_iff_psdOn (x : ℝ) (φ : ι → ℝ → ℝ) : PFMat x φ ↔ PSDOn (gram x φ) (poleVec φ) := by p2m_exact_reverting @P2MW.S_RH_Flips_pfMat_iff_psdOn.solution

end

end RH.Flips
