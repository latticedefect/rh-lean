-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.C.completedRiemannZeta_critical_conj
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_C_completedRiemannZeta_critical_conj
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Counting.C

section
open Complex

/-- For real t, the completed zeta value at 1/2 + it equals its own complex conjugate, hence is real. -/
@[blueprint "thm:rh-counting-c-completedriemannzeta-critical-conj"]
theorem completedRiemannZeta_critical_conj (t : ℝ) :
    starRingEnd ℂ (completedRiemannZeta (1 / 2 + (t : ℂ) * I)) = completedRiemannZeta (1 / 2 + (t : ℂ) * I) := by p2m_exact_reverting @P2MW.S_RH_Counting_C_completedRiemannZeta_critical_conj.solution

end

end RH.Counting.C
