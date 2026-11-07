-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.Fp_intertwine
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_Fp_intertwine
import Definitions.Def_RH_Triangle_Companion
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- Fp p * Pint p = Pint p * prodMap (Vop p) (Wop p). -/
@[blueprint "thm:rh-companion-fp-intertwine"]
theorem Fp_intertwine (p : ℕ) : Fp p * Pint p = Pint p * LinearMap.prodMap (Vop p) (Wop p) := by p2m_exact_reverting @P2MW.S_RH_Companion_Fp_intertwine.solution

end

end RH.Companion
