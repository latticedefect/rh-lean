-- GENERATED statement from intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean@1b6325c2 (whole file; commit 1b6325c2, plans 2026-11-11/vitali leeyang: VitaliLeeYang) :: RH.VitaliLeeYang.frequently_segment
-- (intake copy intake/raw/plans_2026-11-11/vitali_leeyang/VitaliLeeYang.lean; laid out at the pin as module Plans.Nov11.VitaliLeeYang = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_VitaliLeeYang_frequently_segment
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.VitaliLeeYang

noncomputable section
open Complex Filter Topology Metric Set

/-- The real points of `(a, b)` accumulate at the midpoint: a property of every real point of the segment holds
frequently near `(a + b)/2`, punctured. Proof path: lets the doors take convergence on a segment of the line. -/
@[blueprint "thm:rh-vitalileeyang-frequently-segment"]
theorem frequently_segment {a b : ℝ} (hab : a < b) {P : ℂ → Prop} (hP : ∀ t ∈ Ioo a b, P (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (((a + b) / 2 : ℝ) : ℂ), P z := by p2m_exact_reverting @P2MW.S_RH_VitaliLeeYang_frequently_segment.solution

end

end RH.VitaliLeeYang
