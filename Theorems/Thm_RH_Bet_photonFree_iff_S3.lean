-- GENERATED statement from intake/raw/plans_2026-11-01/bet/Bet.lean@52d7e1eb (whole file; commit 52d7e1eb, the frequency split, the UV threshold, S1+S2 => PFAt and the refutation of S2 (Door-2 Fourier copies stay as helpers)) :: RH.Bet.photonFree_iff_S3
-- (intake copy intake/raw/plans_2026-11-01/bet/Bet.lean; laid out at the pin as module Plans.Nov01.Bet = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bet_photonFree_iff_S3
import Definitions.Def_RH_DoorsMisc_Bet
import Definitions.Def_RH_Thesis_PhotonFree
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Bet

section
open MeasureTheory RH.Thesis RH.Bet.D2
open scoped ArithmeticFunction

/-- Photon-free positivity holds globally if and only if S3 x (Tcut x) holds for every x > 1. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the equivalence of photon-free positivity at level x with the compensation inequality at every cut T ≥ T(x). -/
@[blueprint "thm:rh-bet-photonfree-iff-s3"]
theorem photonFree_iff_S3 : RH.Thesis.PhotonFree.PhotonFreePositivity ↔ ∀ x : ℝ, 1 < x → S3 x (Tcut x) := by p2m_exact_reverting @P2MW.S_RH_Bet_photonFree_iff_S3.solution

end

end RH.Bet
