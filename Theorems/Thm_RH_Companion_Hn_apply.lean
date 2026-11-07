-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.Hn_apply
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_Hn_apply
import Definitions.Def_RH_Triangle_Companion
import Definitions.Def_RH_NaturalHodge
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- Hn n g = heckeW n g. -/
@[blueprint "thm:rh-companion-hn-apply", simp] theorem Hn_apply (n : ℕ) (g : ℝ → ℝ) : Hn n g = heckeW n g := by p2m_exact_reverting @P2MW.S_RH_Companion_Hn_apply.solution

end

end RH.Companion
