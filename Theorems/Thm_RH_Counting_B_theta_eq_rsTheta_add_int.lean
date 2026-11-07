-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.theta_eq_rsTheta_add_int
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_theta_eq_rsTheta_add_int
import Definitions.Def_RH_DoorsMisc_Counting
import Definitions.Def_RH_Thesis_Kerr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- For every `t`, there is an integer `k` with `theta t = RH.Thesis.Kerr.rsTheta t + 2π k`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Riemann-Siegel phase: the archimedean kernel equals 2θ′ for the continuous phase branch θ, with the polar form of Gamma. -/
@[blueprint "thm:rh-counting-b-theta-eq-rstheta-add-int"]
theorem theta_eq_rsTheta_add_int (t : ℝ) :
    ∃ k : ℤ, theta t = RH.Thesis.Kerr.rsTheta t + 2 * Real.pi * k := by p2m_exact_reverting @P2MW.S_RH_Counting_B_theta_eq_rsTheta_add_int.solution

end

end RH.Counting.B
