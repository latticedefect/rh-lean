-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.pfMat_of_nondeg_dilation
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_pfMat_of_nondeg_dilation
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
open RH.Thesis RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- For `n ≥ 1` and a family `φ` of level-`(n+1)` windows whose undilated dilation path is continuous and non-degenerate up to `n+1`, `PFMat n φ` holds. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-pfmat-of-nondeg-dilation"]
theorem pfMat_of_nondeg_dilation {n : ℕ} (hn : 1 ≤ n) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow ((n : ℝ) + 1) (φ i))
    (hcont : DilationContinuous (undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1))
    (hnd : NondegAlong (undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1)) : PFMat (n : ℝ) φ := by p2m_exact_reverting @P2MW.S_RH_Flips_pfMat_of_nondeg_dilation.solution

end

end RH.Flips
