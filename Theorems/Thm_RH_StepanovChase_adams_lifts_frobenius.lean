-- GENERATED statement from intake/raw/plans_2026-11-03/stepanov_chase/StepanovChase.lean@95891d37 (whole file; commit 95891d37, the curves-versus-zeta obstruction pieces) :: RH.Plans.StepanovChase.adams_lifts_frobenius
-- (intake copy intake/raw/plans_2026-11-03/stepanov_chase/StepanovChase.lean; laid out at the pin as module Plans.Nov03.StepanovChase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_StepanovChase_adams_lifts_frobenius
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic

namespace RH.StepanovChase

section
open Polynomial

/-- For prime p and f ∈ ℤ[X], expand p f reduced mod p equals (f reduced mod p)^p. -/
@[blueprint "thm:rh-stepanovchase-adams-lifts-frobenius"]
theorem adams_lifts_frobenius (p : ℕ) [Fact p.Prime] (f : ℤ[X]) :
    (expand ℤ p f).map (Int.castRingHom (ZMod p)) = (f.map (Int.castRingHom (ZMod p))) ^ p := by p2m_exact_reverting @P2MW.S_RH_StepanovChase_adams_lifts_frobenius.solution

end

end RH.StepanovChase
