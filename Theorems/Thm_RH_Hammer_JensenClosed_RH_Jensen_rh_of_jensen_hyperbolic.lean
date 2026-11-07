-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_rh_of_jensen_hyperbolic
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- If `jensenPoly d 0` is hyperbolic for every `d >= 1`, then Mathlib's `RiemannHypothesis` holds. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants) — DOOR: (∀ d≥1, Hyperbolic (jensenPoly d 0)) → Mathlib RiemannHypothesis (Pólya 1927 ⇐ direction, shift 0) -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-rh-of-jensen-hyperbolic"]
theorem rh_of_jensen_hyperbolic (h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0)) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_rh_of_jensen_hyperbolic.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
