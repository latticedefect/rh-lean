-- GENERATED definitions from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: RH.DeepRH.tailTerm, RH.DeepRH.primeSum
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean; laid out at the pin as module Plans.Oct31.DeepRHPrime = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DeepRH

open Complex Filter Topology MeasureTheory Set
open Complex Filter Topology

noncomputable def tailTerm (n : ℕ) (s : ℂ) : ℂ :=
  if n.Prime then Complex.log (1 - (n : ℂ) ^ (-s)) + (n : ℂ) ^ (-s) else 0

noncomputable def primeSum (N : ℕ) (s : ℂ) : ℂ := ∑ p ∈ N.primesBelow, (p : ℂ) ^ (-s)

end RH.DeepRH
