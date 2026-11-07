-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.dilate_one
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_dilate_one
import Definitions.Def_RH_DoorsMisc_Flips
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
open RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- `dilate 1 g = g`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the dilation of level-2 windows to level t and the translation of photon-free matrix positivity into positive semidefiniteness of the Gram matrix. -/
@[blueprint "thm:rh-flips-dilate-one"]
theorem dilate_one (g : ℝ → ℝ) : dilate 1 g = g := by p2m_exact_reverting @P2MW.S_RH_Flips_dilate_one.solution

end

end RH.Flips
