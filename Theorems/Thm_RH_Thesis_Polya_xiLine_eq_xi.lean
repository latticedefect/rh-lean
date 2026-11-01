-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.xiLine_eq_xi
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_xiLine_eq_xi
import Definitions.Def_RH_Thesis_Polya
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)
open MeasureTheory

/-- **`Ξ` is the sealed `ξ` on the critical line**: `Ξ(z) = ξ(1/2 + i z)`, `ξ = RH.Thesis.Xi.xi` (frozen, unit 11). -/
@[blueprint "thm:thesis-polya-xiline-eq-xi"]
theorem xiLine_eq_xi (z : ℂ) : xiLine z = xi (1 / 2 + I * z) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_xiLine_eq_xi.solution

end

end RH.Thesis.Polya
