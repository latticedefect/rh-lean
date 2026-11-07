-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.pfSpan_of_dilation
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_pfSpan_of_dilation
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Flips

section
open Matrix
open RH.Thesis RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- For a family of level-2 windows with `2 ≤ b`, `DilationContinuous ψ b` and `NondegAlong ψ b`, `PFSpan b (dilFam ψ b)` holds. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-pfspan-of-dilation"]
theorem pfSpan_of_dilation {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {b : ℝ} (hb : 2 ≤ b)
    (hcont : DilationContinuous ψ b) (hnd : NondegAlong ψ b) : PFSpan b (dilFam ψ b) := by p2m_exact_reverting @P2MW.S_RH_Flips_pfSpan_of_dilation.solution

end

end RH.Flips
