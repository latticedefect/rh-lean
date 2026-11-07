-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.C.Zr_eq_amp_mul
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_C_Zr_eq_amp_mul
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

/-- The real value Zr t, as a complex number, equals A(t) · exp(iθ(t)) · ζ(1/2 + it). -/
@[blueprint "thm:rh-counting-c-zr-eq-amp-mul"]
theorem Zr_eq_amp_mul (t : ℝ) :
    (Zr t : ℂ) = (gammaAmp t : ℂ) * (Complex.exp ((theta t : ℂ) * I) * riemannZeta (1 / 2 + (t : ℂ) * I)) := by p2m_exact_reverting @P2MW.S_RH_Counting_C_Zr_eq_amp_mul.solution

end

end RH.Counting.C
