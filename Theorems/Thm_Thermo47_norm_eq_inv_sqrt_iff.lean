-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.norm_eq_inv_sqrt_iff
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_norm_eq_inv_sqrt_iff
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For $q>1$, $|q^{-s}|=1/\sqrt q$ exactly when $\mathrm{Re}\,s=1/2$. -/
@[blueprint "thm:thermo47-norm-eq-inv-sqrt-iff"]
theorem norm_eq_inv_sqrt_iff {q : ℝ} (hq : 1 < q) (s : ℂ) :
    ‖((q : ℂ)) ^ (-s)‖ = 1 / Real.sqrt q ↔ s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_Thermo47_norm_eq_inv_sqrt_iff.solution

end

end Thermo47
