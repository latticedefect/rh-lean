-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.D_nonpos_first
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_D_nonpos_first
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- On $(0,b]$ with $b\le u_1$, $D\le0$ follows from $\beta\le\Phi^{(4)}(0)/3$, $\Phi\le\Phi(0)$ and explicit numerical bounds. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — D ≤ 0 from evenness and a monotone chain with α increasing and β decreasing, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-d-nonpos-first"]
theorem D_nonpos_first (hpos : ∀ t, 0 < t → 0 < S 0 t) (C : Chain) {b A0 A4 al : ℝ} (hb : 0 < b) (hbu : b ≤ u1)
    (h0 : S 0 0 ≤ A0) (h4 : S 4 0 ≤ A4) (hal : S 1 b ≤ b * al) (hal0 : al < 0) (hA0 : 0 ≤ A0)
    (hfin : A0 * (A4 / 3) ≤ al ^ 2) : ∀ t ∈ Set.Ioc 0 b, Dfun t ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_D_nonpos_first.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
