-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.map_ldl
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_map_ldl
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Casting `L * diagonal D * Lᵀ` from `ℚ` to `ℝ` equals the product of the cast matrices. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — cast of L D Lᵀ. -/
@[blueprint "thm:rh-fillm8-map-ldl"]
theorem map_ldl (L : Matrix n n ℚ) (D : n → ℚ) :
    (L * diagonal D * Lᵀ).map (Rat.cast : ℚ → ℝ)
      = L.map (Rat.cast : ℚ → ℝ) * diagonal (fun i => (D i : ℝ)) * (L.map (Rat.cast : ℚ → ℝ))ᵀ := by p2m_exact_reverting @P2MW.S_RH_FillM8_map_ldl.solution

end

end RH.FillM8
