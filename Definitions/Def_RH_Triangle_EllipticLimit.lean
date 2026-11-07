-- GENERATED definitions from intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean@301053b6 (whole file; commit 301053b6, the order-n elliptic term of a triangle group: ellipticKernel_limit (Parts A-C, canonical), its Fourier pair and image-sum forms (Parts D-E)) :: phiA, Hq, hh, ellipticKernel, logis
-- (intake copy intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean; laid out at the pin as module Plans.Nov02.EllipticLimit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

noncomputable def phiA (u : ℝ) : ℝ := if u = 0 then 0 else cos (π*u/2) / sin (π*u/2) - 2/(π*u)

end

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

noncomputable def Hq (r q : ℝ) : ℝ := r * dslope Real.sinh 0 (r*q) * Real.sinh (r*(π-q)) / Real.sinc q

end

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- `hh r p = sinh(rp) sinh(r(π-p)) / sin p`, continuously extended to `[0,π]`. -/
noncomputable def hh (r p : ℝ) : ℝ := Hq r (min p (π - p))

end

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

noncomputable def ellipticKernel (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ioo 0 n, Real.cosh ((π - 2 * π * k / n) * r) / (2 * n * Real.sin (π * k / n))) / Real.cosh (π * r)

end

section
open Filter Topology Real MeasureTheory Set
open scoped FourierTransform

/-- The logistic change of variables `ℝ ≃ (0,1)`, `r ↦ 1/(1+e^{-2πr})`. -/
noncomputable def logis (r : ℝ) : ℝ := (1 + Real.exp (-(2*π*r)))⁻¹

end
