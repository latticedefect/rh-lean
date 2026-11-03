-- GENERATED statement from Prove2me 2d150ddd-d47f-443c-b7c1-0b875782a2bc (accepted submission 60ad891a-9810-4d50-a652-7474cc1b3d22, waitingintime; statement by waitingintime) :: ConnesGreen.weilPositive_iff_all_full_covariance_bounds
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesGreen/Theorems/Thm_ConnesGreen_weilPositive_iff_all_full_covariance_bounds.lean; its proof is the vendored theorem ConnesGreen.weilPositive_iff_all_full_covariance_bounds of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesGreen.weilPositive_iff_all_full_covariance_bounds.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesGreen_weilPositive_iff_all_full_covariance_bounds
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors

open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open ConnesGreen

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesgreen-weilpositive-iff-all-full-covariance-bounds"]
theorem ConnesGreen.weilPositive_iff_all_full_covariance_bounds :
    (∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
      0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔ ∀ t : ℝ, ∀ ht : 0 < t,
      canonicalNegativeSynthesis t ht ∘L (canonicalNegativeSynthesis t ht).adjoint ≤
        canonicalPositiveCovariance t ht := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesGreen_weilPositive_iff_all_full_covariance_bounds.solution

end RH.P2M
