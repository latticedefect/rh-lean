-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.cubic_root_real_of_disc_nonneg
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_cubic_root_real_of_disc_nonneg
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

/-- A real cubic with nonnegative discriminant and nonzero leading coefficient has only real roots. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — a real cubic with nonnegative discriminant has only real roots, the algebra for the degree-3 Jensen polynomials. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-cubic-root-real-of-disc-nonneg"]
theorem cubic_root_real_of_disc_nonneg {a b c d : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2)
    {z : ℂ} (hz : (a : ℂ) * z ^ 3 + b * z ^ 2 + c * z + d = 0) : z.im = 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_cubic_root_real_of_disc_nonneg.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
