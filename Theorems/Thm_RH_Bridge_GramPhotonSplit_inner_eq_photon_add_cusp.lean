-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean@fadf030c (whole file; commit fadf030c, exact photon/cusp split of a Gram form) :: RH.Bridge.GramPhotonSplit.inner_eq_photon_add_cusp
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean; laid out at the pin as module Plans.Nov01.BridgeGramPhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_GramPhotonSplit_inner_eq_photon_add_cusp
import Definitions.Def_RH_DoorsMisc_BridgeGramPhotonSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs

namespace RH.Bridge.GramPhotonSplit

noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [Fintype ι]

/-- For an orthonormal family v and vectors A, B, ⟪A, B⟫ = Σ_c ⟪A, v_c⟫·⟪v_c, B⟫ + ⟪A − photon v A, B − photon v B⟫. -/
@[blueprint "thm:rh-bridge-gramphotonsplit-inner-eq-photon-add-cusp"]
theorem inner_eq_photon_add_cusp {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) :
    ⟪A, B⟫_ℂ = (∑ c, ⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ) + ⟪A - photon v A, B - photon v B⟫_ℂ := by p2m_exact_reverting @P2MW.S_RH_Bridge_GramPhotonSplit_inner_eq_photon_add_cusp.solution

end

end RH.Bridge.GramPhotonSplit
