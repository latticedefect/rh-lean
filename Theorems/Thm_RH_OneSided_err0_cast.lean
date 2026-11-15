-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.err0_cast
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_err0_cast
import Definitions.Def_RieszReader
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Collab.Mellin
open scoped ArithmeticFunction

@[blueprint "thm:rh-onesided-err0-cast"]
lemma err0_cast (x : ℝ) : ((err0 x : ℝ) : ℂ) = psum (vonM - 1) x := by p2m_exact_reverting @P2MW.S_RH_OneSided_err0_cast.solution

end

end RH.OneSided
