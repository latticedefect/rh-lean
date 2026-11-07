-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.map_qN
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_map_qN
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Casting the rational matrix `s • (diagonal m * (8 • 1 - B*B)) + vecMulVec m m` from `ℚ` to `ℝ` gives the same expression computed over `ℝ`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — cast of the N matrix from ℤ to ℚ to ℝ. -/
@[blueprint "thm:rh-fillm8-map-qn"]
theorem map_qN (s : ℚ) (m : n → ℚ) (B : Matrix n n ℤ) :
    ((s : ℚ) • (diagonal m * ((8 : ℚ) • 1 - B.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ)))
      + vecMulVec m m).map (Rat.cast : ℚ → ℝ)
    = (s : ℝ) • (diagonal (fun i => (m i : ℝ)) * ((8 : ℝ) • 1 - B.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ)))
      + vecMulVec (fun i => (m i : ℝ)) (fun i => (m i : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_FillM8_map_qN.solution

end

end RH.FillM8
