-- MOVED from intake/raw/plans_2026-11-21/closed_polynomial/ExponentEveryLevel.lean@b75b7a677 (whole file, raw).
import Vendor.Nov19.FLTRamanujanLevels import Theorems.Thm_RH_FLTRamanujan_Levels_aeval_ofReal_eq_zero import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_apply import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_of_normPoly import Theorems.Thm_RH_FLTRamanujan_Levels_lam_sq_le_of_ramanujan import Theorems.Thm_RH_FLTRamanujan_Levels_coe_aeval_lattice import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_every_level import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_balance import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_nonneg import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites_vitali import Theorems.Thm_RH_FLTRamanujan_Levels_flt_site_sq_le_four
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentLadder

/-!
# ExponentEveryLevel: the exponent form at every prime level, every Hecke prime, every rung

Tom, 2026-11-21: "don't we have this for all levels".

The record has the bound at every level: `RH.FLTRamanujan.Levels.ramanujan_every_level` (from the FLT tree) and
`lam_sq_le_of_ramanujan` give `λ² ≤ 4ℓ` for every eigenvalue off the constants of the supersingular Hecke matrix `B(ℓ)`
at every prime level `p ≠ ℓ`. Here that one bound is carried to every rung, in exponents.

* `dk lam q x`: the rung-`x` power sum as a function of the eigenvalue (`2`, `λ`, then `λ·d_{x+1} − q·d_x`);
  `pw_eq_dk`: for any pair, `a^x + b^x = dk (a + b) (ab) x`.
* `dk_cos`: with `λ = 2s cos θ` and `q = s²`, `dk λ q x = 2 s^x cos(xθ)`: a rung multiplies the angle.
* `rung_angle`: from `λ² ≤ 4q` alone there is an angle `θ` with `λ = 2√q cos θ`, every rung `2 q^{x/2} cos(xθ)`, and the
  deficit of every rung `4q^x − (rung)² = 4q^x sin²(xθ)`; `dk_sq_le`.
* `rung_of_ramanujan`: the same for every eigenvalue off the constants of a Ramanujan half-step family.
* `rung_every_level`: the same at every prime level `p`, every Hecke prime `ℓ ≠ p`, every eigenvector of `B(ℓ)` off the
  constants, given the twenty FLT statements of `ramanujan_every_level`.

On the proof path: the levels' side of the deficit doors (`RH.FLTRamanujan.Levels.rh_of_flt_deficit_limit`) in exponent
form at every rung; `ζ`'s deficit at a zero `γ` is the same expression with `θ = γ log ℓ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

namespace RH.ExponentEveryLevel

open RH.ExponentLadder

/-! ## Every rung from the first -/

/-- The rung-`x` power sum as a function of the eigenvalue `lam = a + b` and `q = ab`. -/
def dk {R : Type*} [CommRing R] (lam q : R) : ℕ → R
  | 0 => 2
  | 1 => lam
  | (x + 2) => lam * dk lam q (x + 1) - q * dk lam q x

theorem dk_succ_succ {R : Type*} [CommRing R] (lam q : R) (x : ℕ) :
    dk lam q (x + 2) = lam * dk lam q (x + 1) - q * dk lam q x := rfl

theorem pw_eq_dk_aux {R : Type*} [CommRing R] (a b : R) (x : ℕ) :
    pw a b x = dk (a + b) (a * b) x ∧ pw a b (x + 1) = dk (a + b) (a * b) (x + 1) := by
  induction x with
  | zero => exact ⟨by simp [pw, dk, one_add_one_eq_two], by simp [pw, dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, ← ih.1, ← ih.2]
    unfold pw
    ring

/-- For any pair, the rung in exponents is `dk` of the eigenvalue: `a^x + b^x = dk (a + b) (ab) x`. -/
theorem pw_eq_dk {R : Type*} [CommRing R] (a b : R) (x : ℕ) : pw a b x = dk (a + b) (a * b) x :=
  (pw_eq_dk_aux a b x).1

theorem dk_cos_aux (s θ : ℝ) (x : ℕ) :
    dk (2 * s * Real.cos θ) (s ^ 2) x = 2 * s ^ x * Real.cos (x * θ) ∧
      dk (2 * s * Real.cos θ) (s ^ 2) (x + 1) = 2 * s ^ (x + 1) * Real.cos ((x + 1 : ℕ) * θ) := by
  induction x with
  | zero => exact ⟨by simp [dk], by simp [dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, ih.1, ih.2]
    have hc : Real.cos ((n + 1 + 1 : ℕ) * θ) =
        2 * Real.cos θ * Real.cos ((n + 1 : ℕ) * θ) - Real.cos (n * θ) := by
      have e1 : ((n + 1 + 1 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
    rw [hc]
    ring

/-- **A rung multiplies the angle.** With `λ = 2s cos θ` and `q = s²`, the rung `x` is `2 s^x cos(xθ)`. -/
theorem dk_cos (s θ : ℝ) (x : ℕ) : dk (2 * s * Real.cos θ) (s ^ 2) x = 2 * s ^ x * Real.cos (x * θ) :=
  (dk_cos_aux s θ x).1

/-- **Every rung from the first.** If `λ² ≤ 4q` (`q > 0`) there is an angle `θ` with `λ = 2√q cos θ`; every rung is
`2 q^{x/2} cos(xθ)` and its deficit is `4q^x − (rung)² = 4q^x sin²(xθ)`. -/
theorem rung_angle (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt q * Real.cos θ ∧
      ∀ x : ℕ, dk lam q x = 2 * Real.sqrt q ^ x * Real.cos (x * θ) ∧
        4 * q ^ x - dk lam q x ^ 2 = 4 * q ^ x * Real.sin (x * θ) ^ 2 := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have ht2 : (lam / (2 * Real.sqrt q)) ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, hs2, div_le_one (by positivity)]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp (sq_le_one_iff_abs_le_one _ |>.mp ht2)
  have hl : lam = 2 * Real.sqrt q * Real.cos (Real.arccos (lam / (2 * Real.sqrt q))) := by
    rw [Real.cos_arccos h1 h2]
    field_simp
  refine ⟨Real.arccos (lam / (2 * Real.sqrt q)), hl, fun x => ?_⟩
  have hd : dk lam q x = 2 * Real.sqrt q ^ x * Real.cos (x * Real.arccos (lam / (2 * Real.sqrt q))) := by
    have := dk_cos (Real.sqrt q) (Real.arccos (lam / (2 * Real.sqrt q))) x
    rw [← hl, hs2] at this
    exact this
  refine ⟨hd, ?_⟩
  have hpow : (Real.sqrt q ^ x) ^ 2 = q ^ x := by rw [← pow_mul, mul_comm, pow_mul, hs2]
  rw [hd, mul_pow, mul_pow, hpow, Real.sin_sq]
  ring

/-- Under `λ² ≤ 4q` every rung is under its bound: `(rung x)² ≤ 4q^x`. -/
theorem dk_sq_le (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) (x : ℕ) : dk lam q x ^ 2 ≤ 4 * q ^ x := by
  obtain ⟨θ, -, hθ⟩ := rung_angle lam q hq h
  have h1 := (hθ x).2
  have h2 : 0 ≤ 4 * q ^ x * Real.sin (x * θ) ^ 2 := by positivity
  linarith

/-! ## Every Ramanujan family, and every prime level from the FLT tree -/

/-- **Every rung of a Ramanujan family.** An eigenvalue `λ` off the constants of a Ramanujan half-step family is
`2√q cos θ`; its rung `x` is `2 q^{x/2} cos(xθ)` and the deficit of that rung is `4q^x sin²(xθ)`. -/
theorem rung_of_ramanujan {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hq : 0 < F.q) (hram : F.Ramanujan)
    (v : ι → ℝ) (lam : ℝ) (hv : ∀ a, ∑ b, (F.count a b : ℝ) * v b = lam * v a)
    (hperp : ∑ a, F.mass a * v a = 0) (hne : v ≠ 0) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt F.q * Real.cos θ ∧
      ∀ x : ℕ, dk lam (F.q : ℝ) x = 2 * Real.sqrt F.q ^ x * Real.cos (x * θ) ∧
        4 * (F.q : ℝ) ^ x - dk lam (F.q : ℝ) x ^ 2 = 4 * (F.q : ℝ) ^ x * Real.sin (x * θ) ^ 2 :=
  rung_angle lam F.q (by exact_mod_cast hq)
    (RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan F hram v lam hv hperp hne)

open RHIntake.FLTInputs in
/-- **Every prime level, every Hecke prime, every rung, from the FLT tree.** For a prime `p`, a valuation ring `A` over
it, a prime `ℓ ≠ p` and an eigenvector `v ≠ 0` (mass-zero for the place widths) of the transposed supersingular Hecke
matrix `B(ℓ)` with eigenvalue `λ`: there is an angle `θ` with `λ = 2√ℓ cos θ`, every rung is `2 ℓ^{x/2} cos(xθ)`, and the
deficit of every rung is `4ℓ^x sin²(xθ) ≥ 0`, given the twenty FLT statements of `ramanujan_every_level`. On the proof
path: the levels' side of the deficit doors in exponent form, at every level and every rung. -/
theorem rung_every_level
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
    (hperp : ∑ a, v a / (placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt (ℓ : ℕ) * Real.cos θ ∧
      ∀ x : ℕ, dk lam ((ℓ : ℕ) : ℝ) x = 2 * Real.sqrt (ℓ : ℕ) ^ x * Real.cos (x * θ) ∧
        4 * ((ℓ : ℕ) : ℝ) ^ x - dk lam ((ℓ : ℕ) : ℝ) x ^ 2 = 4 * ((ℓ : ℕ) : ℝ) ^ x * Real.sin (x * θ) ^ 2 := by
  obtain ⟨Fm, hq, hcount, hmass, hram⟩ := RH.FLTRamanujan.Levels.ramanujan_every_level hToric hComm hES hSMul hWeil
    hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKr hα hβ hCorr hWcomm hWexch hWpos hPD p hp A hA ℓ hℓp
    (hα _ 1 ℓ) (hβ _ 1 ℓ)
  have hpos : 0 < Fm.q := by rw [hq]; exact ℓ.2.pos
  have h := rung_of_ramanujan Fm hpos hram v lam
    (fun a => by
      rw [← hv a]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [show ((Fm.count a b : ℕ) : ℝ) = ((Fm.count a b : ℤ) : ℝ) by push_cast; rfl, hcount])
    (by rw [← hperp]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [hmass]; ring)
    hne
  rw [hq] at h
  exact h

end RH.ExponentEveryLevel
