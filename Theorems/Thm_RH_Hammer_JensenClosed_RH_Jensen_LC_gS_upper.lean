-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.gS_upper
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_gS_upper
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- Under enclosures of `Yv a` and `exp (-Yv a)`, `Kf a <= Khi` and `sUp <= sigma_hi` with `0 <= sigma_hi`, we get `gS (pl c) a <= Khi * sigma_hi`. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — interval enclosures of Φ^(k) at grid points by exact arithmetic, in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-gs-upper"]
theorem gS_upper (c : List ℝ) (hL : c.length ≤ 8) {a ylo yhi Xlo Xhi Khi σhi : ℝ} (ha : 0 ≤ a)
    (hy1 : ylo ≤ Yv a) (hy2 : Yv a ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ Real.exp (-Yv a)) (hX2 : Real.exp (-Yv a) ≤ Xhi) (hXlo : 0 ≤ Xlo)
    (hK : Kf a ≤ Khi) (hσ : sUp c ylo yhi Xlo Xhi ≤ σhi) (hσ0 : 0 ≤ σhi) : gS (pl c) a ≤ Khi * σhi := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_gS_upper.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
