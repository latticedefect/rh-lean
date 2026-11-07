-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.sigma6_nonpos
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_sigma6_nonpos
import Definitions.Def_RH_Jensen_JensenHardyCollapse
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
open RH.Thesis.Polya
open Filter Topology

/-- The $\sigma_6\le0$ step on a $y$-subinterval, via shifted Horner upper bounds. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — interval enclosures of Φ^(k) at grid points by exact arithmetic, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-sigma6-nonpos"]
theorem sigma6_nonpos {c sh1 sh2 : List ℝ} {yl yr Xlo Xhi y X ρ : ℝ}
    (hsh1 : ∀ s, pl sh1 s = pl c (yl + s)) (hsh2 : ∀ s, pl sh2 s = pl c (4 * yl + s))
    (hy1 : yl ≤ y) (hy2 : y ≤ yr) (hyl : 0 ≤ yl) (hX1 : Xlo ≤ X) (hX2 : X ≤ Xhi) (hXlo : 0 ≤ Xlo)
    (hρ : |ρ| ≤ 18 * pl (absL c) (9 * y) * X ^ 8)
    (hfin : plUp sh1 (yr - yl) + 4 * max (plUp sh2 (4 * yr - 4 * yl) * Xlo ^ 3)
      (plUp sh2 (4 * yr - 4 * yl) * Xhi ^ 3) + 18 * pl (absL c) (9 * yr) * Xhi ^ 8 ≤ 0) :
    pl c y + 4 * pl c (4 * y) * X ^ 3 + ρ ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_sigma6_nonpos.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
