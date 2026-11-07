-- GENERATED statement from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.trace_E
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SheetSwap_trace_E
import Definitions.Def_RH_Triangle_SheetSwap
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.SheetSwap

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a square matrix X over K5 of size n and t in K5, trace (E t X) = n·(1/2 + t/10) + (t/5)·trace X. -/
@[blueprint "thm:rh-sheetswap-trace-e"]
theorem trace_E (X : Matrix n n K5) (t : K5) :
    (E t X).trace = (Fintype.card n : K5) * (1 / 2 + t / 10) + (t / 5) * X.trace := by p2m_exact_reverting @P2MW.S_RH_SheetSwap_trace_E.solution

end

end RH.SheetSwap
