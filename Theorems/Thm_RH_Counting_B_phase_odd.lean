-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.phase_odd
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_phase_odd
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- `phase (-t) = - phase t`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Riemann-Siegel phase: the archimedean kernel equals 2θ′ for the continuous phase branch θ, with the polar form of Gamma. -/
@[blueprint "thm:rh-counting-b-phase-odd"]
theorem phase_odd (t : ℝ) : phase (-t) = - phase t := by p2m_exact_reverting @P2MW.S_RH_Counting_B_phase_odd.solution

end

end RH.Counting.B
