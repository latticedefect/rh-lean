-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean@4fe016ac (lines 7-160; commit 4fe016ac, the Riesz door at every order) :: RH.OneSided.tailMellin_reader
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean; laid out at the pin as module Plans.Nov15.RieszDoor = config preamble + lines 7-160 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_tailMellin_reader
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- The reader's Mellin transform in terms of `errK`. -/
@[blueprint "thm:rh-onesided-tailmellin-reader"]
lemma tailMellin_reader (k : ℕ) (s : ℂ) :
    tailMellin (reader k) s
      = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + (k : ℂ) + 1)) * ((errK k x : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_OneSided_tailMellin_reader.solution

end

end RH.OneSided
