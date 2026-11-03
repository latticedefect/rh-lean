-- GENERATED definitions from intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean@72a9cb8d (whole file; commit 72a9cb8d, the periodized ground state in the critical strip via the theta kernel) :: RH.Plans.BerryKeating.Theta.periodized, RH.Plans.BerryKeating.Theta.poleTerm, RH.Plans.BerryKeating.Theta.periodizedReg, RH.Plans.BerryKeating.Theta.thetaReg
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean; laid out at the pin as module Plans.Nov02.BKTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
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
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- The periodized ground state `P(u) = ∑_{n ≥ 1} ξ(n u)`. -/
noncomputable def periodized (u : ℝ) : ℝ := ∑' n : ℕ, xi (((n : ℝ) + 1) * u)

end

end RH.BerryKeating.Theta

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- The pole term `2^{1/4}/(2u)` of `P` at `0`. -/
noncomputable def poleTerm (u : ℝ) : ℝ := 2 ^ (1 / 4 : ℝ) / 2 * u⁻¹

end

end RH.BerryKeating.Theta

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- The regularised periodized ground state `P(u) − 2^{1/4}/(2u)`. -/
noncomputable def periodizedReg (u : ℝ) : ℝ := periodized u - poleTerm u

end

end RH.BerryKeating.Theta

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- The kernel part: `ϑ(t) − 1 − t^{-1/2}`. -/
noncomputable def thetaReg (t : ℝ) : ℂ :=
  ((HurwitzZeta.evenKernel 0 t : ℝ) : ℂ) - 1 - ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

end

end RH.BerryKeating.Theta
