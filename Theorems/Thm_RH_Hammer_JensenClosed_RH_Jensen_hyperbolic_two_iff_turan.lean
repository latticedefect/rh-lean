-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.hyperbolic_two_iff_turan
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_hyperbolic_two_iff_turan
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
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
open RH.Thesis.Polya

/-- The degree-2 Jensen polynomial at shift $n$ has only real zeros iff $(2n+1)b_nb_{n+2}\le(2n+3)b_{n+1}^2$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — the degree-2 Jensen polynomial is hyperbolic exactly when the Turán inequality holds for the coefficients b_m. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-hyperbolic-two-iff-turan"]
theorem hyperbolic_two_iff_turan (n : ℕ) :
    Hyperbolic (jensenPoly 2 n) ↔ (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_hyperbolic_two_iff_turan.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
