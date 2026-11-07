-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean@fadf030c (whole file; commit fadf030c, exact photon/cusp split of a Gram form) :: RH.Bridge.GramPhotonSplit.low_bound_of_split
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean; laid out at the pin as module Plans.Nov01.BridgeGramPhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_GramPhotonSplit_low_bound_of_split
import Definitions.Def_RH_DoorsMisc_BridgeGramPhotonSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.Bridge.GramPhotonSplit

noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]

/-- For an orthonormal family v and nonnegative D, X, R, ρ, if ‖A − photon v A‖² ≤ D, Σ_c ‖⟪v_c, A⟫‖² ≤ D·X, ‖B‖² ≤ R and Σ_c ‖⟪v_c, B⟫‖² ≤ ρ·R, then ‖⟪A, B⟫‖ ≤ √(D·R)·(√(X·ρ) + 1). -/
@[blueprint "thm:rh-bridge-gramphotonsplit-low-bound-of-split"]
theorem low_bound_of_split {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) {D X R ρ : ℝ}
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hR : 0 ≤ R) (_hρ : 0 ≤ ρ)
    (hcusp : ‖A - photon v A‖ ^ 2 ≤ D) (hph : ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 ≤ D * X)
    (hrow : ‖B‖ ^ 2 ≤ R) (hrowph : ∑ c, ‖⟪v c, B⟫_ℂ‖ ^ 2 ≤ ρ * R) :
    ‖⟪A, B⟫_ℂ‖ ≤ Real.sqrt (D * R) * (Real.sqrt (X * ρ) + 1) := by p2m_exact_reverting @P2MW.S_RH_Bridge_GramPhotonSplit_low_bound_of_split.solution

end

end RH.Bridge.GramPhotonSplit
