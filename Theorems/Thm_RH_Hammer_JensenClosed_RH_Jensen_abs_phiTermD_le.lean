-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.abs_phiTermD_le
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_abs_phiTermD_le
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- For $u\ge0$ the derivative term is bounded by a constant times $n^6e^{-\pi n}e^{13u/2-\pi e^{2u}}$. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — the derivative of Φ and Φ' < 0 for u ≥ 1/100, supplying the Turán hypotheses for the degree-2 Jensen polynomials. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-abs-phitermd-le"]
theorem abs_phiTermD_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    |phiTermD u n| ≤ (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * Real.exp Real.pi *
      ((n : ℝ) ^ 6 * Real.exp (-Real.pi * n)) * Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u)) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_abs_phiTermD_le.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
