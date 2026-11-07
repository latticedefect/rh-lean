-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.gS_split
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_gS_split
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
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

/-- The generic series splits as $K(\sum_{n<m}fN_n+\rho)$ with an explicit geometric tail bound on $\rho$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — an explicit geometric tail bound for the Φ^(k) series, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-gs-split"]
theorem gS_split (c : List ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) {q0 : ℝ} (hq0 : q0 < 1)
    (hq : Real.exp (-((2 * m + 1) * Yv u - 2 * (c.length + 1) / m)) ≤ q0) :
    ∃ ρ : ℝ, |ρ| ≤ (m : ℝ) ^ 2 * pl (absL c) ((m : ℝ) ^ 2 * Yv u) *
        Real.exp (-(((m : ℝ) ^ 2 - 1) * Yv u)) / (1 - q0) ∧
      gS (pl c) u = Kf u * (∑ n ∈ Finset.range m, fN (pl c) (Yv u) n + ρ) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_gS_split.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
