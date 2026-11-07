-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.archKernel_eq_two_thetaDeriv
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_archKernel_eq_two_thetaDeriv
import Definitions.Def_RH_DoorsMisc_Counting
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- The archimedean kernel k(τ) of the Weil form equals twice the derivative of the continuous Riemann-Siegel phase θ at τ. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Riemann-Siegel phase: the archimedean kernel equals 2θ′ for the continuous phase branch θ, with the polar form of Gamma. -/
@[blueprint "thm:rh-counting-b-archkernel-eq-two-thetaderiv"]
theorem archKernel_eq_two_thetaDeriv (τ : ℝ) : archKernel τ = 2 * deriv theta τ := by p2m_exact_reverting @P2MW.S_RH_Counting_B_archKernel_eq_two_thetaDeriv.solution

end

end RH.Counting.B
