-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.A.throat_eq_thermal
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_A_throat_eq_thermal
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Counting.A

section
open Complex

/-- 1/√(cosh x) equals the thermal two-point function thermal (1/4) x. -/
@[blueprint "thm:rh-counting-a-throat-eq-thermal"]
theorem throat_eq_thermal (x : ℝ) : 1 / Real.sqrt (Real.cosh x) = thermal (1 / 4) x := by p2m_exact_reverting @P2MW.S_RH_Counting_A_throat_eq_thermal.solution

end

end RH.Counting.A
