-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean@eb441684 (whole file except the chunks of the pasted duplicates (config spans); commit eb441684, Theta_E8 = E4, Z_E8 = 240 2^-s zeta(s) zeta(s-3) and the E8 lines) :: RH.Plans.DLadder.rE8_eq
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean; laid out at the pin as module Plans.Nov02.DLadder = config preamble + lines 1-63, 94-94, 100-100, 118-118, 135-135, 164-168, 192-198, 201-201, 209-209, 214-214, 227-227, 254-254, 260-260, 268-268, 272-272, 286-292, 297-297, 299-299, 302-302, 305-305, 308-308, 315-315, 324-324, 330-330, 339-339, 348-348, 351-351, 355-355, 359-359, 364-364, 368-368, 373-373, 376-376, 380-380, 384-384, 401-401, 424-424, 448-448, 458-464, 472-472, 479-479, 484-484, 488-488, 495-495, 500-506, 509-509, 517-519, 521-521, 533-533, 544-544, 557-557, 591-591, 598-598, 613-613, 645-645, 649-649, 668-668, 675-675, 680-680, 685-685, 695-695, 698-698, 701-701, 709-709, 715-715, 729-729, 740-740, 745-745, 755-759, 762-762, 785-785, 791-791, 795-795, 810-810, 821-827, 830-830, 833-833, 835-835, 837-837, 847-847, 852-852, 859-859, 866-866, 873-873, 876-876, 879-879, 882-882, 886-886, 889-889, 892-892, 902-902, 907-907, 912-912, 917-917, 922-922, 930-930, 933-933, 941-941, 947-947, 954-1612 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_rE8_eq
import Definitions.Def_RH_DLadder
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder

section
open Real MeasureTheory Filter Topology Asymptotics
open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

open ModularForm EisensteinSeries UpperHalfPlane ArithmeticFunction in
/-- **`r(n) = 240 σ₃(n)`**: the number of vectors of `E₈` with `vᵀE₈v = 2n` is `240 · ∑_{d | n} d³` for `n ≥ 1`
(`240` roots at `n = 1`, `2160` vectors at `n = 2`). From `Θ_{E8} = E₄` and Mathlib's `q`-expansion of `E₄`. -/
@[blueprint "thm:rh-dladder-re8-eq"]
theorem rE8_eq (n : ℕ) (hn : 1 ≤ n) : rE8 n = 240 * ArithmeticFunction.sigma 3 n := by p2m_exact_reverting @P2MW.S_RH_DLadder_rE8_eq.solution

end

end RH.DLadder
