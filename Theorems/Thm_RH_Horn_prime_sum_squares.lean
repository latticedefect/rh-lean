-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.prime_sum_squares
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_prime_sum_squares
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Operations
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- The sum over n of Λ(n)/n · G(2 log n) equals the sum over m of the indicator of perfect squares times Λ(m)/√m · G(log m). Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the limit pairing expressed as the archimedean term minus the Lefschetz term of Weil's form, given that the zeta part is a prime sum. -/
@[blueprint "thm:rh-horn-prime-sum-squares"]
theorem prime_sum_squares (G : ℝ → ℝ) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / n * G (2 * Real.log n)
      = ∑' m : ℕ, (Set.range fun n : ℕ => n ^ 2).indicator
          (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℝ) / Real.sqrt (m : ℝ) * G (Real.log m)) m := by p2m_exact_reverting @P2MW.S_RH_Horn_prime_sum_squares.solution

end

end RH.Horn
