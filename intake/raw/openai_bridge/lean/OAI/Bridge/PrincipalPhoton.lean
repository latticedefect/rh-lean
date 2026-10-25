import OAI.Bridge.PhotonTargetEta0
import OAI.NumberTheory.DirichletL.Detector.PrincipalInput
import OAI.NumberTheory.DirichletL.Detector.FixedEuler
import OAI.NumberTheory.DirichletL.Hecke.FiniteDeletion

/-!
# OpenAI's principal row is the photon (2026-10-20)

OpenAI's high side splits the probe exactly into the principal row and the non-principal rows
(`compensatedRowTripleIntegral_principal_split`). `ProbeBraid.probe_braid` equates that split with our exact
photon/cusp split of the low side. This file makes the term-by-term match on the principal row.

OpenAI's own evaluation (`principalRowIntegral_eq_sourceMultiplier`) writes the principal row's integrand as the
signal amplitude times **two trivial-character L-functions** `L(fixedSourcePrincipal S, 6z) · L(fixedSourcePrincipal S, w)`.
These are the photon's flavours; the signal is their residue at the photon poles `z = 1/6`, `w = 1`.

* `fixedSourcePrincipal_mask` (**proved**): `fixedSourcePrincipal S` is the mask of `η₀` at `∏ S`.
* `LFunction_fixedSourcePrincipal_eq_photon` (**proved**): `L(fixedSourcePrincipal S, s) = L_photon(s) · (Euler factors at S)`,
  where `L_photon = photonTargetEta0.L` is our photon target (`photonTarget_eta0_L`).
* `principalRowIntegral_eq_photon` (**proved**): OpenAI's principal row, written through our photon target.
-/

namespace OAI

noncomputable section
open scoped Classical
open MeasureTheory

namespace Bridge.PrincipalPhoton
open SevenEighths SevenEighths.HeckeFamily SevenEighths.ProbePhysical Bridge.Hurwitz Bridge.PhotonEta0
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- **The photon target equals OpenAI's `L(η₀)`** off `{0, 1}`, restated. -/
theorem photon_eq_eta0 {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    LFunction η₀ s = photonTargetEta0.L s := (photonTarget_eta0_L h0 h1).symm

/-- **`fixedSourcePrincipal S` is the mask of `η₀` at `∏ S`.** -/
theorem fixedSourcePrincipal_mask (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (I : Ideal O) :
    idealCoeff (fixedSourcePrincipal S hS) I =
      if IsCoprime I (fixedSourcePrincipal S hS).modulus then idealCoeff η₀ I else 0 := by
  by_cases hI : I = ⊥
  · subst hI
    rw [← Ideal.zero_eq_bot, idealCoeff_zero, idealCoeff_zero, ite_self]
  · have hmod : (fixedSourcePrincipal S hS).modulus = ∏ P ∈ S, P := rfl
    have hη : idealCoeff η₀ I = 1 := by
      let _ : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid ActualEisensteinCubic.K
      have hg : Submodule.IsPrincipal.generator I ≠ 0 := by
        rwa [Ne, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero]
      rw [← Ideal.span_singleton_generator I, idealCoeff_span η₀ hg, elementCoeff_eta0]
    rw [hmod, hη]
    unfold fixedSourcePrincipal
    rw [HeckeRayFamily.idealCoeff_character, RayOrthogonality.idealCharacter_one]
    simp only [hI, ite_false]

/-- **The photon flavours of OpenAI's principal row are our photon target**, with the Euler factors at `S` deleted. -/
theorem LFunction_fixedSourcePrincipal_eq_photon (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) :
    LFunction (fixedSourcePrincipal S hS) s =
      photonTargetEta0.L s * HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS).modulus η₀ s := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  rw [HeckeFiniteDeletion.LFunction_eq_of_mask (fixedSourcePrincipal S hS) η₀
    (fixedSourcePrincipal_mask S hS) hs h1, photon_eq_eta0 h0 h1]

section Row
open CompletedGauss SevenEighths.ProbeMellinBoundary SevenEighths.PrincipalMellinResidues
  SevenEighths.ProbeFiniteProductBounds

/-- **OpenAI's principal row, written through our photon target.** Both flavours
`L(fixedSourcePrincipal S, 6z)` and `L(fixedSourcePrincipal S, w)` in OpenAI's evaluation
`principalRowIntegral_eq_sourceMultiplier` are replaced by `photonTargetEta0.L` times the Euler factors at `S`
(on the integration lines `Re(6z) = 12`, `Re w = 3`). -/
theorem principalRowIntegral_eq_photon {K : ℕ} (η : HeckeFamily.Character)
    (S : Finset Id) (hS : SourceExclusions S) (P : Fin K → PrimeIdeal)
    (hP : Function.Injective P) (hPS : ∀ i, (P i).val ∉ S)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) :
    principalRowIntegral η S (fun i => primaryGenerator (P i).val) W0 W1 X Y Z =
      ((1/(2*Real.pi):ℝ):ℂ)^3 * ∫ t : HeightSpace,
        sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) ((3:ℂ)+t.1.1*Complex.I)
          (globalClosedCorrection η S ((3:ℂ)+t.1.1*Complex.I))
          (slotMultiplier η Finset.univ (fun i => {P i}) (fun _ _ => 1) ((3:ℂ)+t.1.1*Complex.I))
          ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I) *
        (photonTargetEta0.L (6*((2:ℂ)+t.1.2*Complex.I)) *
          HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS.prime).modulus η₀
            (6*((2:ℂ)+t.1.2*Complex.I))) *
        (photonTargetEta0.L ((3:ℂ)+t.2*Complex.I) *
          HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS.prime).modulus η₀
            ((3:ℂ)+t.2*Complex.I)) ∂heightMeasure := by
  rw [principalRowIntegral_eq_sourceMultiplier η S hS P hP hPS]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have hz : (6*((2:ℂ)+t.1.2*Complex.I)).re = 12 := by
    norm_num [Complex.add_re, Complex.mul_re]
  have hw : ((3:ℂ)+t.2*Complex.I).re = 3 := by
    norm_num [Complex.add_re, Complex.mul_re]
  have hz1 : 6*((2:ℂ)+t.1.2*Complex.I) ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hz] at this; norm_num at this
  have hw1 : (3:ℂ)+t.2*Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hw] at this; norm_num at this
  dsimp only
  rw [LFunction_fixedSourcePrincipal_eq_photon S hS.prime (by rw [hz]; norm_num) hz1,
    LFunction_fixedSourcePrincipal_eq_photon S hS.prime (by rw [hw]; norm_num) hw1, mul_assoc]

end Row

end Bridge.PrincipalPhoton

end

end OAI

#print axioms OAI.Bridge.PrincipalPhoton.LFunction_fixedSourcePrincipal_eq_photon
#print axioms OAI.Bridge.PrincipalPhoton.fixedSourcePrincipal_mask
#print axioms OAI.Bridge.PrincipalPhoton.principalRowIntegral_eq_photon
