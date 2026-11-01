-- GENERATED definitions from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.xiLine, RH.Door3.Phi, RH.Door3.H, RH.Door3.RealRooted
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- Pólya's `Ξ(t) = ξ(1/2 + i t)`. -/
noncomputable def xiLine (t : ℂ) : ℂ := xi (1 / 2 + t * I)

end

end RH.Thesis.Polya

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- Pólya's kernel in the thesis normalisation (`RiemannHypothesis.PolyaKernel.Phi`). -/
noncomputable def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

end

end RH.Thesis.Polya

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- **The de Bruijn–Newman flow** `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du` (thesis `RHClose.DeBruijnNewman.H`). -/
noncomputable def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)

end

end RH.Thesis.Polya

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- `H t` has only real zeros. -/
def RealRooted (t : ℝ) : Prop := ∀ z : ℂ, H t z = 0 → z.im = 0

end

end RH.Thesis.Polya
