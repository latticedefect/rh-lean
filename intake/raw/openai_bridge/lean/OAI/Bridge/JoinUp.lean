import OAI.Bridge.ProbeBraid
import OAI.Bridge.PrincipalPhoton

/-!
# Joined: OpenAI's probe, low photon split = photon principal row + free rows (2026-10-20)

`ProbeBraid.probe_braid`: OpenAI's probe, with our exact photon/cusp split inside the low integral, equals OpenAI's
high split, the principal row plus the free rows `u ≠ 1`.
`PrincipalPhoton.principalRowIntegral_eq_photon`: OpenAI's principal row, with both trivial-character factors
written through our photon target `photonTargetEta0.L` (`= L(η₀)`), times the Euler factors at `S`.

`probe_joined` (**proved**) joins them into one exact identity on OpenAI's probe:

  low integral of (photon pairing + cusp pairing)
    = (1/2π)³ ∫ sourceMultiplier · (L_photon(6z)·E_S(6z)) · (L_photon(w)·E_S(w))  +  Σ_{u ≠ 1} free rows.

The left side is the low side split exactly at the photon. The first term on the right is the high side's photon,
through the same photon target the tower converges to (`PhotonFrontAny.photon_zero_pinned_eta0`). The free rows
are the high side's cusp.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory CompletedGauss

namespace Bridge.JoinUp
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy
open Bridge.ProbeBraid Bridge.PrincipalPhoton Bridge.PhotonEta0 Bridge.Hurwitz
open RayFourExpansion CanonicalQuadraticSieve ProbeCompleted ProbeMellinBoundary
open HeckeInverseAmplification SevenEighths.PrincipalMellinResidues SevenEighths.ProbeFiniteProductBounds
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- **The braid, joined to the photon.** -/
theorem probe_joined (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (hSE : SourceExclusions S) (hSne : S.Nonempty)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (P : Fin 0 → ProbePhysical.PrimeIdeal) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ R : Finset O, ∀ {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R),
      (∀ σ, Orthonormal ℂ (u σ)) →
      (Real.sqrt (lowPhysicalScale (calibrationForSet S hS) X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) *
          ∑ σ : RayRing,
            ((∑ c, ⟪ampVec (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1
                    X Y R σ v, u σ c⟫_ℂ *
                  ⟪u σ c, rowVec R (probeRows η (calibrationForSet S hS) Z) σ⟫_ℂ) +
              ⟪ampVec (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v -
                  photon (u σ) (ampVec (calibrationForSet S hS)
                    (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v),
                rowVec R (probeRows η (calibrationForSet S hS) Z) σ -
                  photon (u σ) (rowVec R (probeRows η (calibrationForSet S hS) Z) σ)⟫_ℂ) =
      (((1/(2*Real.pi):ℝ):ℂ)^3 * ∫ t : HeightSpace,
        sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hSE.prime) ((3:ℂ)+t.1.1*Complex.I)
          (globalClosedCorrection η S ((3:ℂ)+t.1.1*Complex.I))
          (slotMultiplier η Finset.univ (fun i => {P i}) (fun _ _ => 1) ((3:ℂ)+t.1.1*Complex.I))
          ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I) *
        (photonTargetEta0.L (6*((2:ℂ)+t.1.2*Complex.I)) *
          HeckeFiniteDeletion.factors (fixedSourcePrincipal S hSE.prime).modulus η₀
            (6*((2:ℂ)+t.1.2*Complex.I))) *
        (photonTargetEta0.L ((3:ℂ)+t.2*Complex.I) *
          HeckeFiniteDeletion.factors (fixedSourcePrincipal S hSE.prime).modulus η₀
            ((3:ℂ)+t.2*Complex.I)) ∂heightMeasure) +
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) (fun i => primaryGenerator (P i).val)
            W0 W1 X Y Z u := by
  obtain ⟨R, hR⟩ := probe_braid η S hS hSE.prime hSE.bad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (fun i => primaryGenerator (P i).val) X Y Z hX hY hZ
  refine ⟨R, fun u hu => ?_⟩
  rw [hR u hu, principalRowIntegral_eq_photon η S hSE P (fun a => a.elim0) (fun i => i.elim0)]

end Bridge.JoinUp

end

end OAI

#print axioms OAI.Bridge.JoinUp.probe_joined
