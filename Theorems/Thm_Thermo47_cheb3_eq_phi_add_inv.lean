-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.cheb3_eq_phi_add_inv
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cheb3_eq_phi_add_inv
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real

/-- The k-th orbit term equals $\varphi^{2^{k+1}}+\varphi^{-2^{k+1}}$. -/
@[blueprint "thm:thermo47-cheb3-eq-phi-add-inv"]
theorem cheb3_eq_phi_add_inv (k : ℕ) :
    (cheb 3 k : ℝ) = goldenRatio ^ (2 ^ (k + 1)) + (goldenRatio ^ (2 ^ (k + 1)))⁻¹ := by p2m_exact_reverting @P2MW.S_Thermo47_cheb3_eq_phi_add_inv.solution

end

end Thermo47
