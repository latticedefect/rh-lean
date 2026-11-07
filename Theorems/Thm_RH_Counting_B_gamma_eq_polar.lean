-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.gamma_eq_polar
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_gamma_eq_polar
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Counting.B

section
open Complex
open RH.Thesis

/-- Γ(1/4 + it/2) equals its norm times exp(i(θ(t) + (t/2) log π)), with θ the continuous phase. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Riemann-Siegel phase: the archimedean kernel equals 2θ′ for the continuous phase branch θ, with the polar form of Gamma. -/
@[blueprint "thm:rh-counting-b-gamma-eq-polar"]
theorem gamma_eq_polar (t : ℝ) :
    Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)
      = (‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖ : ℂ) *
        Complex.exp (((theta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by p2m_exact_reverting @P2MW.S_RH_Counting_B_gamma_eq_polar.solution

end

end RH.Counting.B
