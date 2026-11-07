-- GENERATED statement from intake/raw/plans_2026-11-03/stepanov_chase/StepanovChase.lean@95891d37 (whole file; commit 95891d37, the curves-versus-zeta obstruction pieces) :: RH.Plans.StepanovChase.hasseDeriv_X_pow_ne_zero_charZero
-- (intake copy intake/raw/plans_2026-11-03/stepanov_chase/StepanovChase.lean; laid out at the pin as module Plans.Nov03.StepanovChase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_StepanovChase_hasseDeriv_X_pow_ne_zero_charZero
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs

namespace RH.StepanovChase

section
open Polynomial

/-- In a field of characteristic zero, for b ≤ q the b-th Hasse derivative of X^q is nonzero. -/
@[blueprint "thm:rh-stepanovchase-hassederiv-x-pow-ne-zero-charzero"]
theorem hasseDeriv_X_pow_ne_zero_charZero {F : Type*} [Field F] [CharZero F] {q b : ℕ} (hbq : b ≤ q) :
    hasseDeriv b ((X : F[X]) ^ q) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_StepanovChase_hasseDeriv_X_pow_ne_zero_charZero.solution

end

end RH.StepanovChase
