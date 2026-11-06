-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.gap263
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_gap263
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- For `x : Fin 23 → ℝ` with `∑ i, x i = 0`, `(2 + 1 - 2 * Real.sqrt 2) * ∑ i, x i ^ 2 / LD263.m i ≤ x ⬝ᵥ (lap LD263.m 3 (LD263.B 2) *ᵥ x)`, where `LD263` is built from the integer data `c263`. Proof path: ramanujan chain — spectral gap at q=263 -/
@[blueprint "thm:rh-fillm8-gap263"]
theorem gap263 (x : Fin 23 → ℝ) (hx : ∑ i, x i = 0) :
    (((2 : ℕ) : ℝ) + 1 - 2 * Real.sqrt 2) * ∑ i, x i ^ 2 / LD263.m i
      ≤ x ⬝ᵥ (lap LD263.m (((2 : ℕ) : ℝ) + 1) (LD263.B 2) *ᵥ x) := by p2m_exact_reverting @P2MW.S_RH_FillM8_gap263.solution

end

end RH.FillM8
