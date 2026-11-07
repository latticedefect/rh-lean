-- GENERATED statement from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.sheets_brandt167
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SheetSwap_sheets_brandt167
import Definitions.Def_RH_Triangle_SheetSwap
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- For the 2×2 matrix Xb, SheetPair sigmaMat Xb holds, E(√5) Xb and E(-√5) Xb each have trace 1, Bk acts on iotaK of the images of E(√5) Xb and E(-√5) Xb by the eigenvalues gold5⁻¹ and -gold5 respectively, and sigmaV exchanges iotaK (E(√5) Xb *ᵥ castV w) and iotaK (E(-√5) Xb *ᵥ castV w) for integral w. -/
@[blueprint "thm:rh-sheetswap-sheets-brandt167"]
theorem sheets_brandt167 :
    SheetPair (sigmaMat : Matrix (Fin 2) (Fin 2) K5 →+* Matrix (Fin 2) (Fin 2) K5) Xb ∧
      (E r5 Xb).trace = 1 ∧ (E (-r5) Xb).trace = 1 ∧
      (∀ w : Fin 2 → K5, Bk *ᵥ iotaK (E r5 Xb *ᵥ w) = gold5⁻¹ • iotaK (E r5 Xb *ᵥ w)) ∧
      (∀ w : Fin 2 → K5, Bk *ᵥ iotaK (E (-r5) Xb *ᵥ w) = (-gold5) • iotaK (E (-r5) Xb *ᵥ w)) ∧
      (∀ w : Fin 2 → ℤ, sigmaV (iotaK (E r5 Xb *ᵥ castV w)) = iotaK (E (-r5) Xb *ᵥ castV w)) ∧
      (∀ w : Fin 2 → ℤ, sigmaV (iotaK (E (-r5) Xb *ᵥ castV w)) = iotaK (E r5 Xb *ᵥ castV w)) := by p2m_exact_reverting @P2MW.S_RH_SheetSwap_sheets_brandt167.solution

end

end RH.SheetSwap
