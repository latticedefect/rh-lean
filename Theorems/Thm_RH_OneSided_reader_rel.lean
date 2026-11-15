-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean@4fe016ac (lines 7-160; commit 4fe016ac, the Riesz door at every order) :: RH.OneSided.reader_rel
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean; laid out at the pin as module Plans.Nov15.RieszDoor = config preamble + lines 7-160 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_reader_rel
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- **The Mellin relation at every order**: `s (s+1) ⋯ (s+k) · zetaReg(s) · ∫₁^∞ x^(−s−k−1) errK k x dx
= −zetaReg′(s) − zetaSing(s) zetaReg(s)` for `Re s > 3`. -/
@[blueprint "thm:rh-onesided-reader-rel"]
theorem reader_rel (k : ℕ) : ∀ s : ℂ, (3 : ℝ) < s.re →
    Dk k s * zetaReg s * tailMellin (reader k) s = -deriv zetaReg s - zetaSing s * zetaReg s := by p2m_exact_reverting @P2MW.S_RH_OneSided_reader_rel.solution

end

end RH.OneSided
