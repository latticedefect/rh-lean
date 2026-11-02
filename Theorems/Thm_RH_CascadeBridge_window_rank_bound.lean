-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/CascadeBridge.lean@ba066e64 (whole file except the chunks of the pasted duplicates (config spans); commit ba066e64, the cascade bridge and the D = 16 rung) :: RH.Plans.CascadeBridge.window_rank_bound
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/CascadeBridge.lean; laid out at the pin as module Plans.Nov02.CascadeBridge = config preamble + lines 1-400, 404-408, 412-412, 415-415, 418-418, 435-435, 443-443, 446-446, 453-453, 464-464, 472-472, 477-477, 482-482, 488-488, 492-492, 495-495, 498-498, 503-503, 508-508, 513-513, 520-520, 531-531, 535-535, 538-538, 544-544, 547-547, 550-550, 552-552, 554-554, 557-557, 562-562, 568-568, 572-572, 602-602, 611-611, 614-614, 619-619, 622-622, 626-626, 629-629, 632-816, 820-929, 953-959, 962-962, 970-970, 975-975, 988-988, 1015-1015, 1021-1021, 1029-1029, 1033-1033, 1047-1053, 1058-1060, 1063-1063, 1066-1066, 1069-1069, 1076-1076, 1085-1085, 1091-1091, 1100-1100, 1109-1109, 1112-1112, 1116-1116, 1120-1120, 1125-1125, 1129-1129, 1134-1134, 1137-1137, 1141-1141, 1145-1145, 1162-1162, 1185-1185, 1209-1209, 1219-1225, 1233-1233, 1240-1240, 1245-1245, 1249-1249, 1256-1256, 1261-1272, 1275-1275, 1298-1298, 1304-1304, 1308-1308, 1323-1330, 1333-1333, 1336-1336, 1338-1338, 1340-1340, 1350-1350, 1355-1356, 1363-1363, 1370-1394, 1397-1397, 1402-1402, 1409-1409, 1411-1424, 1428-1428, 1434-1455, 1458-1470, 1481-1485, 1491-1552, 1562-1562, 1565-1565, 1573-1625, 1628-1628, 1631-1631, 1637-1637, 1643-1643, 1651-1651, 1663-1855, 1886-1886, 1892-1892, 1910-1910, 1927-1927, 1956-2044, 2051-2098, 2102-2128, 2133-2133, 2138-2138, 2148-2524 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CascadeBridge_window_rank_bound
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.CascadeBridge

section
open ArithmeticFunction
open RH.Thesis

/-- **The rank caveat for windows.** Let `U : S → V` be linear on a space `S` of test functions, with
`weilForm x g = −B(Ug, Ug)` on `S`, `V` finite-dimensional and `B(H,H) > 0`. If `g₁, …, g_m ∈ S` have positive Weil
form on every nonzero combination (the Weil Gram of the family is positive definite), then `m + 1 ≤ dim V`. -/
@[blueprint "thm:rh-cascadebridge-window-rank-bound"]
theorem window_rank_bound {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (H : V) (hpos : 0 < B H H) {x : ℝ} (S : Submodule ℝ (ℝ → ℝ))
    (U : S →ₗ[ℝ] V) (hweil : ∀ g : S, weilForm x g = -(B (U g) (U g)))
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ S)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) :
    m + 1 ≤ Module.finrank ℝ V := by p2m_exact_reverting @P2MW.S_RH_CascadeBridge_window_rank_bound.solution

end

end RH.CascadeBridge
