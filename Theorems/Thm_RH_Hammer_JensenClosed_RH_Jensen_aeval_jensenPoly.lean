-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.aeval_jensenPoly
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_aeval_jensenPoly
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- Evaluating `jensenPoly d n` at `w` gives `∑ j ≤ d, (d.choose j * γ (n + j)) * w^j`. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants) — defines Jensen poly/Hyperbolic; degree-2 hyperbolic ⇔ Turán inequality -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-aeval-jensenpoly"]
theorem aeval_jensenPoly (d n : ℕ) (w : ℂ) :
    Polynomial.aeval w (jensenPoly d n) =
      ∑ j ∈ Finset.range (d + 1), (((d.choose j : ℝ) * γ (n + j) : ℝ) : ℂ) * w ^ j := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_aeval_jensenPoly.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
