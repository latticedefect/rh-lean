-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.gS_split3
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_gS_split3
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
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

/-- For $u\ge0$, $S=K(p(y)+4p(4y)e^{-3y}+\rho)$ with $|\rho|\le18|p|(9y)e^{-8y}$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — interval enclosures of Φ^(k) at grid points by exact arithmetic, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-gs-split3"]
theorem gS_split3 (c : List ℝ) (hL : c.length ≤ 8) {u : ℝ} (hu : 0 ≤ u) :
    ∃ ρ : ℝ, |ρ| ≤ 18 * pl (absL c) (9 * Yv u) * Real.exp (-Yv u) ^ 8 ∧
      gS (pl c) u = Kf u * (pl c (Yv u) + 4 * pl c (4 * Yv u) * Real.exp (-Yv u) ^ 3 + ρ) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_gS_split3.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
