-- GENERATED definitions from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: ZetaPoleDoor.kern, ZetaPoleDoor.EN
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean; laid out at the pin as module Plans.Oct31.DeepRHPrime = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.DeepRH

open Complex Filter Topology MeasureTheory Set

/-- The correction kernel `k(t) = (1 - 1/t) / log t`. -/
noncomputable def kern (t : ℝ) : ℝ := (1 - t⁻¹) / Real.log t

noncomputable def EN (N : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * ((kern t : ℝ) : ℂ)

end RH.DeepRH
