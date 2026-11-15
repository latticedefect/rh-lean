-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.reader_rel_zero
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_reader_rel_zero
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

/-- `s · zetaReg(s) · ∫₁^∞ x^(−s−1) err0(x) dx = −zetaReg′(s) − zetaSing(s) zetaReg(s)` for `Re s > 2`: the
Abel-summation identity of the Dirichlet series and the derivative of `zetaReg`. -/
@[blueprint "thm:rh-onesided-reader-rel-zero"]
theorem reader_rel_zero {s : ℂ} (hs : 2 < s.re) :
    Dk 0 s * zetaReg s * tailMellin (reader 0) s = -deriv zetaReg s - zetaSing s * zetaReg s := by p2m_exact_reverting @P2MW.S_RH_OneSided_reader_rel_zero.solution

end

end RH.OneSided
