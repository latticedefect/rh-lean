import Vendor.P2M.Theorems.Thm_ConnesGreen_weilPositive_iff_all_full_covariance_bounds
import Vendor.P2M.Theorems.Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH
import Vendor.P2M.Definitions.Def_ConnesGreen_RG0_original_actors
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_mathlib_RH_iff_all_full_covariance_bounds -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

theorem solution :
    RiemannHypothesis ↔ ∀ t : ℝ, ∀ ht : 0 < t,
      canonicalNegativeSynthesis t ht ∘L (canonicalNegativeSynthesis t ht).adjoint ≤
        canonicalPositiveCovariance t ht :=
  ConnesRZFrontier.weilPositive_iff_mathlib_RH.symm.trans
    ConnesGreen.weilPositive_iff_all_full_covariance_bounds
