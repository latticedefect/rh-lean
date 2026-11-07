-- GENERATED definitions from intake/raw/plans_2026-11-03/screw/Screw.lean@7865a33b (whole file; commit 7865a33b, Suzuki: RH iff Psi >= 0) :: RH.Plans.Screw.lerch, RH.Plans.Screw.Cconst, RH.Plans.Screw.Psi
-- (intake copy intake/raw/plans_2026-11-03/screw/Screw.lean; laid out at the pin as module Plans.Nov03.Screw = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Screw

section
open Real RH.Thesis ArithmeticFunction

/-- `Φ(z, 2, ¼) = Σ_{k ≥ 0} zᵏ / (k + ¼)²` (Hurwitz–Lerch). -/
noncomputable def lerch (z : ℝ) : ℝ := ∑' k : ℕ, z ^ k / ((k : ℝ) + 1 / 4) ^ 2

end

end RH.Screw

namespace RH.Screw

section
open Real RH.Thesis ArithmeticFunction

/-- `C = Φ(1, 2, ¼) = π² + 8G`. -/
noncomputable def Cconst : ℝ := lerch 1

end

end RH.Screw

namespace RH.Screw

section
open Real RH.Thesis ArithmeticFunction

/-- **Suzuki's screw function**, `Ψ(t) = ½ · W_{eᵗ}(box_{t/2})`. -/
noncomputable def Psi (t : ℝ) : ℝ :=
  4 * (exp (t / 2) + exp (-t / 2) - 2)
  - ∑ n ∈ Finset.Icc 1 ⌊exp t⌋₊, Λ n / Real.sqrt n * (t - Real.log n)
  + t / 2 * archKernel 0
  + 1 / 4 * (Cconst - exp (-t / 2) * lerch (exp (-2 * t)))

end

end RH.Screw
