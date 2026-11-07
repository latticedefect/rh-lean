-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.γ_turan_iff_b
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_γ_turan_iff_b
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

/-- $\gamma_n\gamma_{n+2}\le\gamma_{n+1}^2$ iff $(2n+1)b_nb_{n+2}\le(2n+3)b_{n+1}^2$. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants) — defines Jensen poly/Hyperbolic; degree-2 hyperbolic ⇔ Turán inequality -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-turan-iff-b"]
theorem γ_turan_iff_b (n : ℕ) :
    γ (n + 2) * γ n ≤ γ (n + 1) ^ 2 ↔
      (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_γ_turan_iff_b.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
