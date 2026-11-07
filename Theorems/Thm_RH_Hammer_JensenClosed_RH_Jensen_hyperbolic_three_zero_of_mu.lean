-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.hyperbolic_three_zero_of_mu
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_hyperbolic_three_zero_of_mu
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

/-- Writing $b_m=\mu_m\cdot$ (Gaussian moment), the shift-0 degree-3 Jensen polynomial is hyperbolic if the higher-order Turán inequality holds for $\mu$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — the degree-3 Jensen polynomial and its cubic-discriminant criterion for hyperbolicity. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-hyperbolic-three-zero-of-mu"]
theorem hyperbolic_three_zero_of_mu (c : ℝ) (hc : 0 < c) (μ : ℕ → ℝ)
    (hb0 : b 0 = μ 0 * c) (hb1 : b 1 = μ 1 * (c / 2)) (hb2 : b 2 = μ 2 * (3 * c / 4))
    (hb3 : b 3 = μ 3 * (15 * c / 8))
    (h : (μ 1 * μ 2 - μ 0 * μ 3) ^ 2 ≤ 4 * (μ 1 ^ 2 - μ 0 * μ 2) * (μ 2 ^ 2 - μ 1 * μ 3)) :
    Hyperbolic (jensenPoly 3 0) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_hyperbolic_three_zero_of_mu.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
