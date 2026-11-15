-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedDoor.lean@253d45b5 (lines 8-247; commit 253d45b5, the abstract one-sided step for zetaReg) :: RH.OneSided.integrableOn_pow
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/OneSidedDoor.lean; laid out at the pin as module Plans.Nov15.OneSidedDoor = config preamble + lines 8-247 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_integrableOn_pow
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology

/-- The power term is integrable against the Mellin weight when `½ + ε < Re s`. -/
@[blueprint "thm:rh-onesided-integrableon-pow"]
lemma integrableOn_pow (s : ℂ) (ε : ℝ) (hs : 1 / 2 + ε < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)) (Ioi 1) := by p2m_exact_reverting @P2MW.S_RH_OneSided_integrableOn_pow.solution

end

end RH.OneSided
