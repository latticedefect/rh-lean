-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.L167_ramanujan_abs
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_L167_ramanujan_abs
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.Thesis.Ramanujan167

/-- For `v : Fin 15 → ℝ` nonzero with `L167data.m ⬝ᵥ v = 0` and `L167data.B 2 *ᵥ v = lam • v`, the Ramanujan bound `|lam| ≤ 2 * √2` (from `brandt167_ramanujan`, `lam^2 ≤ 8`). Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — the level builder specialised to the level-167 data. -/
@[blueprint "thm:rh-estower-l167-ramanujan-abs"]
theorem L167_ramanujan_abs (v : Fin 15 → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : L167data.m ⬝ᵥ v = 0)
    (hev : L167data.B 2 *ᵥ v = lam • v) : abs lam ≤ 2 * Real.sqrt 2 := by p2m_exact_reverting @P2MW.S_RH_EsTower_L167_ramanujan_abs.solution

end

end RH.EsTower
