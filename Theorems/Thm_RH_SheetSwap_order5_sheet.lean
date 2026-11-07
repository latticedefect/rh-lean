-- GENERATED statement from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.order5_sheet
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SheetSwap_order5_sheet
import Definitions.Def_RH_Triangle_SheetSwap
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- For A in SL₂(K5) (a 2×2 matrix with det A = 1), A^5 = 1 and A ≠ 1, either trace A = lam √5, E(√5)(A + A^4) = 1 and E(-√5)(A + A^4) = 0, or trace A = lam (-√5), E(√5)(A + A^4) = 0 and E(-√5)(A + A^4) = 1; moreover trace (A^2) = sigma (trace A) and trace (sigmaMat A) = sigma (trace A). -/
@[blueprint "thm:rh-sheetswap-order5-sheet"]
theorem order5_sheet (A : Matrix (Fin 2) (Fin 2) K5) (hdet : A.det = 1) (h5 : A ^ 5 = 1) (hne : A ≠ 1) :
    ((A.trace = lam r5 ∧ E r5 (A + A ^ 4) = 1 ∧ E (-r5) (A + A ^ 4) = 0) ∨
      (A.trace = lam (-r5) ∧ E r5 (A + A ^ 4) = 0 ∧ E (-r5) (A + A ^ 4) = 1)) ∧
    (A ^ 2).trace = sigma A.trace ∧ (sigmaMat A).trace = sigma A.trace := by p2m_exact_reverting @P2MW.S_RH_SheetSwap_order5_sheet.solution

end

end RH.SheetSwap
