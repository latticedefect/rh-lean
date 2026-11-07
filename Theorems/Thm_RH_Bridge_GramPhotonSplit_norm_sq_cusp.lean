-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean@fadf030c (whole file; commit fadf030c, exact photon/cusp split of a Gram form) :: RH.Bridge.GramPhotonSplit.norm_sq_cusp
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean; laid out at the pin as module Plans.Nov01.BridgeGramPhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_GramPhotonSplit_norm_sq_cusp
import Definitions.Def_RH_DoorsMisc_BridgeGramPhotonSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.Bridge.GramPhotonSplit

noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]

/-- For an orthonormal family v, ‖A − photon v A‖² = ‖A‖² − Σ_c ‖⟪v_c, A⟫‖². -/
@[blueprint "thm:rh-bridge-gramphotonsplit-norm-sq-cusp"]
theorem norm_sq_cusp {v : ι → E} (hv : Orthonormal ℂ v) (A : E) :
    ‖A - photon v A‖ ^ 2 = ‖A‖ ^ 2 - ∑ c, ‖⟪v c, A⟫_ℂ‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Bridge_GramPhotonSplit_norm_sq_cusp.solution

end

end RH.Bridge.GramPhotonSplit
