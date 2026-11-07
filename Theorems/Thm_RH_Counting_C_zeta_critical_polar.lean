-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.C.zeta_critical_polar
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_C_zeta_critical_polar
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Counting.C

section
open Complex
open RH.Counting.B

/-- ζ(1/2 + it) = exp(-iθ(t)) · hardyZ t. -/
@[blueprint "thm:rh-counting-c-zeta-critical-polar"]
theorem zeta_critical_polar (t : ℝ) :
    riemannZeta (1 / 2 + (t : ℂ) * I) = Complex.exp (-(theta t : ℂ) * I) * (hardyZ t : ℂ) := by p2m_exact_reverting @P2MW.S_RH_Counting_C_zeta_critical_polar.solution

end

end RH.Counting.C
