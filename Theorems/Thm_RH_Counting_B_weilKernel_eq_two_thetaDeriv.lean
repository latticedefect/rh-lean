-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.weilKernel_eq_two_thetaDeriv
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_weilKernel_eq_two_thetaDeriv
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Counting.B

section
open Complex
open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim

/-- `weilKernel x τ = 2 * (deriv theta τ - primeSym x τ)`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Weil form as a thermal floor minus prime flips, so that RH amounts to the floor dominating the flips on pole-free windows. -/
@[blueprint "thm:rh-counting-b-weilkernel-eq-two-thetaderiv"]
theorem weilKernel_eq_two_thetaDeriv (x τ : ℝ) :
    weilKernel x τ = 2 * (deriv theta τ - primeSym x τ) := by p2m_exact_reverting @P2MW.S_RH_Counting_B_weilKernel_eq_two_thetaDeriv.solution

end

end RH.Counting.B
