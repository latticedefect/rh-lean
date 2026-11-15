-- GENERATED definitions from intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean@be609d42 (lines 1-2, 31-590; commit be609d42, Seth Schultz's Landau lemma on nonnegative Mellin transforms, his file as it is apart from its header comment) :: DesertTargetAudit.V305.tailMellin, DesertTargetAudit.V305.tailFun, DesertTargetAudit.V305.logPow, DesertTargetAudit.V305.momentTerm
-- (intake copy intake/raw/lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean; laid out at the pin as module Plans.Nov15.NonnegativeMellinBoundary = config preamble + lines 1-2, 31-590 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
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
import Mathlib.Topology.Defs.Filter

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

noncomputable def tailMellin (h : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 1,
    (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ)

end

end DesertTargetAudit.V305

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

/-- The integrand of `tailMellin`, as a function of `x`. Reducible, so that it is
definitionally the interface lambda. -/
noncomputable abbrev tailFun (h : ℝ → ℝ) (s : ℂ) : ℝ → ℂ :=
  fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ)

end

end DesertTargetAudit.V305

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

/-- Amplitude weighted by `(-log x)^n`. -/
noncomputable def logPow (h : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  fun y => (-Real.log y) ^ n * h y

end

end DesertTargetAudit.V305

namespace DesertTargetAudit.V305

section
open MeasureTheory Set Filter Topology

/-- The `n`-th Tonelli term at real centre `s₀` and shift `t`. -/
noncomputable def momentTerm (h : ℝ → ℝ) (s₀ t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  t ^ n / (n.factorial : ℝ) * (Real.log x ^ n * (x ^ (-s₀ - 1 / 2) * h x))

end

end DesertTargetAudit.V305
