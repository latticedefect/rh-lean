-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.sigma_encl
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_sigma_encl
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

/-- Interval enclosure of $\sigma=p(y)+4p(4y)X^3+\rho$ from enclosures of $y$, $X$ and a bound on $\rho$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — interval enclosures of Φ^(k) at grid points by exact arithmetic, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-sigma-encl"]
theorem sigma_encl (c : List ℝ) {y X ρ ylo yhi Xlo Xhi T : ℝ} (hy1 : ylo ≤ y) (hy2 : y ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ X) (hX2 : X ≤ Xhi) (hXlo : 0 ≤ Xlo) (hρ : |ρ| ≤ T) :
    (pl c ylo - (yhi - ylo) * plD (absL c) yhi) +
        4 * min ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
          ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) - T ≤
      pl c y + 4 * pl c (4 * y) * X ^ 3 + ρ ∧
    pl c y + 4 * pl c (4 * y) * X ^ 3 + ρ ≤
      (pl c ylo + (yhi - ylo) * plD (absL c) yhi) +
        4 * max ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
          ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) + T := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_sigma_encl.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
