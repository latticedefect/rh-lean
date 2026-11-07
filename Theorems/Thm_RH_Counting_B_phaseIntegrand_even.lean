-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.phaseIntegrand_even
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_phaseIntegrand_even
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Counting.B

section
open Complex

/-- The phase integrand `(1/2) * Re (digamma (1/4 + s/2 * I))` is even in `s`. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Riemann-Siegel phase: the archimedean kernel equals 2θ′ for the continuous phase branch θ, with the polar form of Gamma. -/
@[blueprint "thm:rh-counting-b-phaseintegrand-even"]
theorem phaseIntegrand_even (s : ℝ) :
    (1 / 2) * (Complex.digamma (1 / 4 + ((-s : ℝ) : ℂ) / 2 * I)).re
      = (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).re := by p2m_exact_reverting @P2MW.S_RH_Counting_B_phaseIntegrand_even.solution

end

end RH.Counting.B
