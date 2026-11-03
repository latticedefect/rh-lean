-- GENERATED statement from Prove2me d14c35c8-1fdf-44e1-a7f1-564be792a4e0 (accepted submission 6a251b45-ebd8-43e8-b193-248a679a25a0, waitingintime; statement by waitingintime) :: ConnesGreen.weil_re_ge_overlap_shift_energy
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesGreen/Theorems/Thm_ConnesGreen_weil_re_ge_overlap_shift_energy.lean; its proof is the vendored theorem ConnesGreen.weil_re_ge_overlap_shift_energy of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesGreen.weil_re_ge_overlap_shift_energy.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesGreen_weil_re_ge_overlap_shift_energy
import Vendor.P2M.Definitions.Def_ConnesGreen_arithmetic_overlap_shift

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ContinuousLinearMap Set Filter
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen WeilDefect.MarkerStability

open ConnesGreen

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesgreen-weil-re-ge-overlap-shift-energy"]
theorem ConnesGreen.weil_re_ge_overlap_shift_energy (R : ℝ) (hR : 0 ≤ R)
    (g : ℝ → ℂ) (hg : SupportedTest R g) :
    -arithmeticOverlapShift R * physicalTestEnergy g ≤
      (weilDistribution (conv g (starInv g))).re := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesGreen_weil_re_ge_overlap_shift_energy.solution

end RH.P2M
