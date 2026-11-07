-- GENERATED statement from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.iotaK_add
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SheetSwap_iotaK_add
import Definitions.Def_RH_Triangle_SheetSwap
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.SheetSwap

section
open Matrix
open RH.Thesis.GoldenFive

/-- The map iotaK : K5² → K5¹⁵ is additive. -/
@[blueprint "thm:rh-sheetswap-iotak-add"]
theorem iotaK_add (v w : Fin 2 → K5) : iotaK (v + w) = iotaK v + iotaK w := by p2m_exact_reverting @P2MW.S_RH_SheetSwap_iotaK_add.solution

end

end RH.SheetSwap
