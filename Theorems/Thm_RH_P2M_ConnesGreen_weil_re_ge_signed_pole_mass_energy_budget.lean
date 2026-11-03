-- GENERATED statement from Prove2me 3f450682-445b-4d96-b8dc-682c86dfdb17 (accepted submission b3147708-9469-465e-b57e-981dba69452a, waitingintime; statement by waitingintime) :: ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesGreen/Theorems/Thm_ConnesGreen_weil_re_ge_signed_pole_mass_energy_budget.lean; its proof is the vendored theorem ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesGreen_weil_re_ge_signed_pole_mass_energy_budget
import Vendor.P2M.Definitions.Def_ConnesGreen_arithmetic_mass_budget

set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex MeasureTheory ConnesRZ ConnesRZFrontier Set
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
open WeilDefect WeilDefect.ConnesNative ConnesGreen

open ConnesGreen

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesgreen-weil-re-ge-signed-pole-mass-energy-budget"]
theorem ConnesGreen.weil_re_ge_signed_pole_mass_energy_budget
    (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : SupportedTest T g) :
    (Zeta23.EF.gammaBracket B -
      (Zeta23.EF.gammaBracket B - Zeta23.EF.gammaBracket 0) *
        (2 * B * T / Real.pi) - 2 * (Real.sinh T - T)) * (∫ s : ℝ, ‖g s‖ ^ 2) -
      min (2 * activePrimeWeight T * (∫ s : ℝ, ‖g s‖ ^ 2))
        (8 * T * activePrimeWeight T * physicalTestEnergy g) ≤
          (weilDistribution (conv g (starInv g))).re := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesGreen_weil_re_ge_signed_pole_mass_energy_budget.solution

end RH.P2M
