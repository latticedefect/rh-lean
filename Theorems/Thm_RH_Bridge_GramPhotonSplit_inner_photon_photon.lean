-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean@fadf030c (whole file; commit fadf030c, exact photon/cusp split of a Gram form) :: RH.Bridge.GramPhotonSplit.inner_photon_photon
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean; laid out at the pin as module Plans.Nov01.BridgeGramPhotonSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_GramPhotonSplit_inner_photon_photon
import Definitions.Def_RH_DoorsMisc_BridgeGramPhotonSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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

/-- For an orthonormal family v, ⟪photon v A, photon v B⟫ = Σ_c ⟪A, v_c⟫·⟪v_c, B⟫. -/
@[blueprint "thm:rh-bridge-gramphotonsplit-inner-photon-photon"]
theorem inner_photon_photon {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) :
    ⟪photon v A, photon v B⟫_ℂ = ∑ c, ⟪A, v c⟫_ℂ * ⟪v c, B⟫_ℂ := by p2m_exact_reverting @P2MW.S_RH_Bridge_GramPhotonSplit_inner_photon_photon.solution

end

end RH.Bridge.GramPhotonSplit
