-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives) :: RH.WLevel.e8_to_d16
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean; laid out at the pin as module Plans.Nov05.WLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WLevel_e8_to_d16
import Definitions.Def_RH_Tower_WLevel
import Definitions.Def_RH_E8Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- The inclusion x -> (x, 0) of the E₈ rung e8Rung.V into the D16⁺ rung d16Rung.V preserves the bilinear form B, sends the photon H of e8Rung to the photon of d16Rung, and commutes with the Fricke maps F. It says nothing about Hecke operators. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the transition map from the E8 level to the D16+ level, x to (x,0), is an isometry preserving the photon and commuting with the Fricke involution. -/
@[blueprint "thm:rh-wlevel-e8-to-d16"]
theorem e8_to_d16 :
    (∀ a b : e8Rung.V, d16Rung.B (LinearMap.inl ℝ _ _ a) (LinearMap.inl ℝ _ _ b) = e8Rung.B a b) ∧
    LinearMap.inl ℝ _ (Fin 8 → ℝ) e8Rung.H = d16Rung.H ∧
    ∀ a : e8Rung.V, LinearMap.inl ℝ _ (Fin 8 → ℝ) (e8Rung.F a) = d16Rung.F (LinearMap.inl ℝ _ _ a) := by p2m_exact_reverting @P2MW.S_RH_WLevel_e8_to_d16.solution

end

end RH.WLevel
