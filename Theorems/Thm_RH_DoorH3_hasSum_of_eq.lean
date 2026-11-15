-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.hasSum_of_eq
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_hasSum_of_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Basic

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate

/-- Rewriting the terms and the value of a sum. -/
@[blueprint "thm:rh-doorh3-hassum-of-eq"]
lemma hasSum_of_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f g : ℤ → α} {a b : α}
    (hfg : ∀ k, f k = g k) (hab : a = b) (h : HasSum g b) : HasSum f a := by p2m_exact_reverting @P2MW.S_RH_DoorH3_hasSum_of_eq.solution

end

end RH.DoorH3
