import OAI.Bridge.LeeYangPrimes
import OAI.Bridge.PhotonLevelCM
import OAI.Bridge.TailOpenAI

/-!
# Route B on the constructed photon levels (2026-10-22)

The route-B theorems take `levels : ℕ → PhotonLevel photonTargetEta0` and three level hypotheses: `hS`
(`‖S_k(n)‖ ≤ A n^α`, `α < 2`), `hN` (`N_k → ∞`) and `hq` (`q_k → ∞`). For the constructed levels
`PhotonLevelCM.photonLevels` (`q_k = 3(k+1)`, `N_k = k+1`) all three are proved: `photonLevels_coeff_bound`
(`A = 600`, `α = 3/2`), `photonLevels_N`, `photonLevels_q`. Here they are discharged, so each theorem's remaining
hypotheses are exactly its open inputs, stated on actual objects.

* `riemannHypothesis_of_photonLevels_strip` (**proved**): RH from `LevelContinuation photonLevels` and the tail clause on
  `ω ≤ 17999/48000` (boxes reaching into `½ < Re s ≤ 41999/48000`). Above 41999/48000 OpenAI supplies the clause
  (`TailOpenAI.tail_above_openai`).
* `riemannHypothesis_of_photonLevels_tail` (**proved**): RH from `TailEventually photonLevels`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.PhotonLevelsRH
open SevenEighths Bridge.PhotonLevelCM Bridge.PhotonEta0 Bridge.PhotonLevels Bridge.PhotonWallBox
  Bridge.TailEventually Bridge.TailOpenAI

theorem alpha_lt : (3 : ℝ) / 2 < 2 := by norm_num

/-- **RH from the strip, on the constructed photon levels.** -/
theorem riemannHypothesis_of_photonLevels_strip (hcont : LevelContinuation photonLevels)
    (hstrip : ∀ ω : ℝ, 0 < ω → ω ≤ 17999 / 48000 → ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ᶠ k in atTop,
      ∃ Gt : ℂ → ℂ, DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 Y) ∧
        (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((photonLevels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
        ∀ w ∈ box (1 / 2 + ω) 0 Y, ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    RiemannHypothesis :=
  riemannHypothesis_of_strip photonLevels alpha_lt photonLevels_coeff_bound photonLevels_N photonLevels_q
    hcont hstrip

/-- **RH from the window tail, on the constructed photon levels.** -/
theorem riemannHypothesis_of_photonLevels_tail (h : TailEventually photonLevels) : RiemannHypothesis :=
  riemannHypothesis_of_tailEventually photonLevels alpha_lt photonLevels_coeff_bound photonLevels_N
    photonLevels_q h

/-- **RH from the golden ladder of boxes, on the constructed photon levels.** -/
theorem riemannHypothesis_of_photonLevels_golden (h : TailGolden photonLevels) : RiemannHypothesis :=
  riemannHypothesis_of_tailGolden photonLevels alpha_lt photonLevels_coeff_bound photonLevels_N photonLevels_q h

/-- **RH from the subordinate tail (Lee–Yang over the primes), on the constructed photon levels.** -/
theorem riemannHypothesis_of_photonLevels_subordinate (h : LeeYangPrimes.TailSubordinate photonLevels) :
    RiemannHypothesis :=
  LeeYangPrimes.riemannHypothesis_of_tailSubordinate photonLevels alpha_lt photonLevels_coeff_bound photonLevels_N
    photonLevels_q h

end Bridge.PhotonLevelsRH

end

end OAI

#print axioms OAI.Bridge.PhotonLevelsRH.riemannHypothesis_of_photonLevels_strip
#print axioms OAI.Bridge.PhotonLevelsRH.riemannHypothesis_of_photonLevels_tail
