import FLTRamanujanLevels
import Vendor.Whole.Nov21.GeometricClock.GeometricClock

/-!
# DeepEveryLevel: deep RH at every prime level, from the FLT tree's geometry

Tom, 2026-11-21: "use geometry".

At every prime level `p`, every Hecke prime `ℓ ≠ p` and every eigenvector of the supersingular Hecke matrix `B(ℓ)` off the
constants, the record's `RH.FLTRamanujan.Levels.ramanujan_every_level` (twenty FLT statements as hypotheses: the curve's
geometry, Eichler–Shimura and Weil) and `lam_sq_le_of_ramanujan` give `λ² ≤ 4ℓ`. Then `RH.GeometricClock.level_deepRH` applies:
the eigenvalue's clock sum `Σ_x (a^x + b^x) u^x / x` converges at every point `u` of the critical circle `|u| = ℓ^{−½}` that is
not one of its two zeros (`deepRH_every_level`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix
open Filter Topology

namespace RH.DeepEveryLevel

open RH.GeometricClock

open RHIntake.FLTInputs in
/-- **Deep RH at every prime level, every Hecke prime.** For an eigenvector `v ≠ 0` (mass-zero) of `B(ℓ)` at the prime level
`p` with eigenvalue `λ`, and a point `u` with `|u| = ℓ^{−½}` that is not a zero of its Euler factor (`a u ≠ 1`, `b u ≠ 1`),
the clock sum `Σ_x (a^x + b^x) u^x / x` converges, given the twenty FLT statements of `ramanujan_every_level`. -/
theorem deepRH_every_level
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) (hp : p.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ (hα _ 1 ℓ) (hβ _ 1 ℓ) b a : ℝ) * v b =
      lam * v a)
    (hperp : ∑ a, v a / (placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0)
    {u : ℂ} (hu : ‖u‖ = (Real.sqrt ((ℓ : ℕ) : ℝ))⁻¹)
    (hAu : satA lam ((ℓ : ℕ) : ℝ) * u ≠ 1) (hBu : satB lam ((ℓ : ℕ) : ℝ) * u ≠ 1) :
    ∃ L : ℂ, Tendsto (levelClockSum ({()} : Finset Unit) (fun _ => lam) ((ℓ : ℕ) : ℝ) u) atTop (𝓝 L) := by
  obtain ⟨Fm, hq, hcount, hmass, hram⟩ := RH.FLTRamanujan.Levels.ramanujan_every_level hToric hComm hES hSMul hWeil
    hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKr hα hβ hCorr hWcomm hWexch hWpos hPD p hp A hA ℓ hℓp
    (hα _ 1 ℓ) (hβ _ 1 ℓ)
  have hlam : lam ^ 2 ≤ 4 * ((ℓ : ℕ) : ℝ) := by
    have h := RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan Fm hram v lam
      (fun a => by
        rw [← hv a]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [show ((Fm.count a b : ℕ) : ℝ) = ((Fm.count a b : ℤ) : ℝ) by push_cast; rfl, hcount])
      (by rw [← hperp]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [hmass]; ring)
      hne
    rw [hq] at h
    exact h
  exact level_deepRH ({()} : Finset Unit) (fun _ => lam) (by exact_mod_cast ℓ.2.pos) (fun _ _ => hlam) hu
    (fun _ _ => hAu) (fun _ _ => hBu)

end RH.DeepEveryLevel
