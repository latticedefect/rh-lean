-- GENERATED statement from intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean@150e2787 (whole file; commit 150e2787, the golden sheet swap (the GD namespace is a copy of golden_digamma/GoldenDigamma, kept as unnoded helpers)) :: RH.Plans.SheetSwap.brandt167_eq
-- (intake copy intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean; laid out at the pin as module Plans.Nov03.SheetSwap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SheetSwap_brandt167_eq
import Definitions.Def_RH_Thesis_GoldenFive
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.SheetSwap

section
open Matrix

/-- The Brandt matrix brandt167 from GoldenFive equals the Brandt matrix brandt167 from Ramanujan167. -/
@[blueprint "thm:rh-sheetswap-brandt167-eq"]
theorem brandt167_eq : RH.Thesis.GoldenFive.brandt167 = RH.Thesis.Ramanujan167.brandt167 := by p2m_exact_reverting @P2MW.S_RH_SheetSwap_brandt167_eq.solution

end

end RH.SheetSwap
