-- GENERATED statement from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.comb_term_trace
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Companion_comb_term_trace
import Definitions.Def_RH_Triangle_Companion
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- For a window g, prime p and k ≠ 0, Λ(p^k)/√(p^k) · autocorr g (k log p) = (log p)/(2 p^k) · ip g (trC (Fp p ^ k) g). -/
@[blueprint "thm:rh-companion-comb-term-trace"]
theorem comb_term_trace {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) / Real.sqrt ((p : ℝ) ^ k) * autocorr g (k * Real.log p)
      = Real.log p / (2 * (p : ℝ) ^ k) * ip g (trC (Fp p ^ k) g) := by p2m_exact_reverting @P2MW.S_RH_Companion_comb_term_trace.solution

end

end RH.Companion
