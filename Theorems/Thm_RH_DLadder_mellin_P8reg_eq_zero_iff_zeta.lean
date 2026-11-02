-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean@eb441684 (whole file except the chunks of the pasted duplicates (config spans); commit eb441684, Theta_E8 = E4, Z_E8 = 240 2^-s zeta(s) zeta(s-3) and the E8 lines) :: RH.Plans.DLadder.mellin_P8reg_eq_zero_iff_zeta
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean; laid out at the pin as module Plans.Nov02.DLadder = config preamble + lines 1-63, 94-94, 100-100, 118-118, 135-135, 164-168, 192-198, 201-201, 209-209, 214-214, 227-227, 254-254, 260-260, 268-268, 272-272, 286-292, 297-297, 299-299, 302-302, 305-305, 308-308, 315-315, 324-324, 330-330, 339-339, 348-348, 351-351, 355-355, 359-359, 364-364, 368-368, 373-373, 376-376, 380-380, 384-384, 401-401, 424-424, 448-448, 458-464, 472-472, 479-479, 484-484, 488-488, 495-495, 500-506, 509-509, 517-519, 521-521, 533-533, 544-544, 557-557, 591-591, 598-598, 613-613, 645-645, 649-649, 668-668, 675-675, 680-680, 685-685, 695-695, 698-698, 701-701, 709-709, 715-715, 729-729, 740-740, 745-745, 755-759, 762-762, 785-785, 791-791, 795-795, 810-810, 821-827, 830-830, 833-833, 835-835, 837-837, 847-847, 852-852, 859-859, 866-866, 873-873, 876-876, 879-879, 882-882, 886-886, 889-889, 892-892, 902-902, 907-907, 912-912, 917-917, 922-922, 930-930, 933-933, 941-941, 947-947, 954-1612 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DLadder_mellin_P8reg_eq_zero_iff_zeta
import Definitions.Def_RH_E8Absorption
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DLadder

section
open RH.E8Absorption
open Real MeasureTheory Filter Topology Asymptotics
open Complex

/-- **D = 8 absorption statement.** In the strip `0 < Re s < 8`, `s ≠ 2`, the regularised Mellin spectrum of the
E8 absorption state `P₈(u) − u^{-8}` vanishes exactly when `ζ(s/2) = 0` or `ζ(s/2 − 3) = 0`; with `w = s/2`
this is the two lines `Re w = 1/2` and `Re w = 7/2` (nontrivial zeros of `ζ(w)`, resp. of `ζ(w − 3)`) under RH. -/
@[blueprint "thm:rh-dladder-mellin-p8reg-eq-zero-iff-zeta"]
theorem mellin_P8reg_eq_zero_iff_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2) :
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ riemannZeta (s / 2 - 3) = 0 := by p2m_exact_reverting @P2MW.S_RH_DLadder_mellin_P8reg_eq_zero_iff_zeta.solution

end

end RH.DLadder
