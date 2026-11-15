-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean@4fe016ac (lines 7-160; commit 4fe016ac, the Riesz door at every order) :: RH.OneSided.tailMellin_reader_succ
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean; laid out at the pin as module Plans.Nov15.RieszDoor = config preamble + lines 7-160 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_tailMellin_reader_succ
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- **One more integration divides the transform by `s + k + 1`.** -/
@[blueprint "thm:rh-onesided-tailmellin-reader-succ"]
theorem tailMellin_reader_succ (k : ℕ) {s : ℂ} (hs : 3 < s.re) :
    tailMellin (reader (k + 1)) s = (s + ((k + 1 : ℕ) : ℂ))⁻¹ * tailMellin (reader k) s := by p2m_exact_reverting @P2MW.S_RH_OneSided_tailMellin_reader_succ.solution

end

end RH.OneSided
