-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.pdOn_of_dilation
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_pdOn_of_dilation
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Flips

section
open Matrix
open RH.Thesis RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- For a family of level-2 windows with `DilationContinuous ψ b` and `NondegAlong ψ b`, the path Gram matrix is positive definite on the orthogonal complement of the path pole vector for every `t ∈ [2, b]`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-pdon-of-dilation"]
theorem pdOn_of_dilation {ψ : ι → ℝ → ℝ} (hψ : ∀ i, IsWindow 2 (ψ i)) {b : ℝ}
    (hcont : DilationContinuous ψ b) (hnd : NondegAlong ψ b) :
    ∀ t ∈ Set.Icc 2 b, PDOn (pathGram ψ t) (pathPole ψ t) := by p2m_exact_reverting @P2MW.S_RH_Flips_pdOn_of_dilation.solution

end

end RH.Flips
