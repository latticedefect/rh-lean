-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.G_lower
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_G_lower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open Filter Topology

/-- An algebraic lower bound for $A(a_1^2-a_0a_2)+B\,a_0a_1$ under perturbations of $a_0,a_1,a_2$ bounded by $R_0,R_1,R_2$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — domination by the n=1 term, reducing to a polynomial inequality in y = πe^{2t} with all positive coefficients, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-g-lower"]
theorem G_lower {A B a0 a1 a2 r0 r1 r2 R0 R1 R2 : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : |r0| ≤ R0) (h1 : |r1| ≤ R1) (h2 : |r2| ≤ R2) :
    A * (a1 ^ 2 - a0 * a2) + B * (a0 * a1) -
        (A * (2 * |a1| * R1 + |a0| * R2 + |a2| * R0 + R0 * R2) + B * (|a0| * R1 + |a1| * R0 + R0 * R1))
      ≤ A * ((a1 + r1) ^ 2 - (a0 + r0) * (a2 + r2)) + B * ((a0 + r0) * (a1 + r1)) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_G_lower.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
