-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.quadratic_realRoots_iff
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_quadratic_realRoots_iff
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory

/-- For $a>0$ the real quadratic $c+2\beta z+az^2$ has only real zeros iff $ac\le\beta^2$. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants) — real quadratic has only real roots ⇔ ac ≤ β² -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-quadratic-realroots-iff"]
theorem quadratic_realRoots_iff {a β c : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (c : ℂ) + 2 * β * z + a * z ^ 2 = 0 → z.im = 0) ↔ a * c ≤ β ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_quadratic_realRoots_iff.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
