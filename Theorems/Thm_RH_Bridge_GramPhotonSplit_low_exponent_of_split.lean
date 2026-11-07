-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean@fadf030c (whole file; commit fadf030c, exact photon/cusp split of a Gram form) :: RH.Bridge.GramPhotonSplit.low_exponent_of_split
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean; laid out at the pin as module Plans.Nov01.BridgeGramPhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_GramPhotonSplit_low_exponent_of_split
import Definitions.Def_RH_DoorsMisc_BridgeGramPhotonSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Bridge.GramPhotonSplit

noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]

/-- For an orthonormal family v and Z ≥ 1, if ‖A − photon v A‖² ≤ Z^d, Σ_c ‖⟪v_c, A⟫‖² ≤ Z^d·Z^(b/6), ‖B‖² ≤ Z^M' and Σ_c ‖⟪v_c, B⟫‖² ≤ Z^(−κ)·Z^M', then ‖⟪A, B⟫‖ ≤ 2·Z^((d + M')/2 + max 0 (b/12 − κ/2)). -/
@[blueprint "thm:rh-bridge-gramphotonsplit-low-exponent-of-split"]
theorem low_exponent_of_split {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) {Z d b M' κ : ℝ}
    (hZ : 1 ≤ Z)
    (hcusp : ‖A - photon v A‖ ^ 2 ≤ Z ^ d) (hph : ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 ≤ Z ^ d * Z ^ (b / 6))
    (hrow : ‖B‖ ^ 2 ≤ Z ^ M') (hrowph : ∑ c, ‖⟪v c, B⟫_ℂ‖ ^ 2 ≤ Z ^ (-κ) * Z ^ M') :
    ‖⟪A, B⟫_ℂ‖ ≤ 2 * Z ^ ((d + M') / 2 + max 0 (b / 12 - κ / 2)) := by p2m_exact_reverting @P2MW.S_RH_Bridge_GramPhotonSplit_low_exponent_of_split.solution

end

end RH.Bridge.GramPhotonSplit
