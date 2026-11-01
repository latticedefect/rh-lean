-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.rh_of_realRooted_near_zero
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_rh_of_realRooted_near_zero
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- **RH from the heat flow, end to end.**  If `H t` is real-rooted at times `t ≥ 0` arbitrarily close to `0` (de Bruijn–Newman
`Λ ≤ 0`), Mathlib's `RiemannHypothesis` holds.  Pólya's `H_zero` is proved, so this hypothesis is the only one left
(the proof of Door 3's `door3_deBruijnNewman`, with its open input `realRooted_near_zero` made a hypothesis). -/
@[blueprint "thm:thesis-polya-rh-of-realrooted-near-zero"]
theorem rh_of_realRooted_near_zero (h : ∀ ε > 0, ∃ t : ℝ, 0 ≤ t ∧ t < ε ∧ RealRooted t) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_rh_of_realRooted_near_zero.solution

end

end RH.Thesis.Polya
