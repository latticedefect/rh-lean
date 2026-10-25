import OAI.Bridge.ProbeBraid
import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData

/-!
# OpenAI's contract probe through the photon (2026-10-21)

OpenAI's contract (`HeckeCommonProbe.PrimitiveContract`, `ForceHalf.PrimitiveContractAt θ`) is filled with
`J = F.probe η = normalizedProbe …`, which is `compensatedPhysicalProbe` with `K` marked slots
(`Detector/FinalAssemblySource.lean`):

* `compensatedPhysicalProbe = Σ_{prime tuples p} (slot weights) · compensatedTuple p`;
* `compensatedTuple p = tupleOperation p …` = `Σ_{J ⊆ slots} (−1)^{|J|} q_J^{−3/2} η̄(p_{Jᶜ}) · markedPhysicalProbe(D = (p_{Jᶜ}))`
  at rescaled `X/q_J, Y/q_J, Z·q_{Jᶜ}`.

`ProbeBraid` split the **slotless** probe (`K = 0`, `D = ⊤`) exactly into photon + cusp. This file does it for **every marked
probe**, the building block of the contract's `J`:

* `markedPhysicalProbe_photon_cusp` (**proved**): for any marked ideal `D`, `markedPhysicalProbe η C D` is the low Mellin integral
  of the exact photon + cusp pairing (`markedPhysicalProbe_low_separated` + `lowSeparatedIntegrand_eq_photon_add_cusp`), for
  every orthonormal photon family.
* `compensatedTuple_photon_cusp` (**proved**): OpenAI's compensated tuple, the inclusion–exclusion over sub-tuples `J`, is the
  same signed combination of photon + cusp integrals (`lowPC`), one per sub-tuple, at the rescaled scales.
* `compensatedPhysicalProbe_photon_cusp` (**proved**): the slot sum of those, `compPC`.
* `sourceProbe_photon_cusp` (**proved**): **OpenAI's contract probe** `F.probe η Z` (`SourceData.probe`, the `J` of
  `common_probe_of_chosen_moments`) equals `compPC … / N`, with `N` OpenAI's normalization. The slot primes are nonzero by
  OpenAI's `pool_supported` and `canonicalSlotSupport_nonzero`.

So the probe-side photon split now applies to the exact object in OpenAI's contract, not only to the slotless probe. The
contract's bounds (`J = O(x^{θ+c+ω})`, `J − signal = O(x^{β+c−σ})`) are untouched here: they become bounds on the photon and
cusp parts.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory CompletedGauss

namespace Bridge.ContractProbe
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy Bridge.ProbeBraid
open RayFourExpansion CanonicalQuadraticSieve ProbeCompleted ProbeMellinBoundary
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- The marked probe's rows. -/
def markedRows (η : HeckeFamily.Character) (C : CalibrationData) (D : Id) (Z : ℝ) : RayRing → O → ℂ :=
  fun σ m => correctedCompletedT C.excluded D (physicalRayRowMonoid η C σ m) gaussianCompletedProfile Z

/-- **Every marked probe, through the photon.** -/
theorem markedPhysicalProbe_photon_cusp (η : HeckeFamily.Character) (C : CalibrationData) (D : Id)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ R : Finset O, ∀ {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R),
      (∀ σ, Orthonormal ℂ (u σ)) →
      markedPhysicalProbe η C D W0 W1 X Y Z =
      (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) *
          ∑ σ : RayRing,
            ((∑ c, ⟪ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v, u σ c⟫_ℂ *
                  ⟪u σ c, rowVec R (markedRows η C D Z) σ⟫_ℂ) +
              ⟪ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v -
                  photon (u σ) (ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v),
                rowVec R (markedRows η C D Z) σ - photon (u σ) (rowVec R (markedRows η C D Z) σ)⟫_ℂ) := by
  set Ω : ℝ → ℂ := lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))
  have hΩc : HasCompactSupport Ω :=
    lowOuterCutoff_compact (a0 * a1) (max 1 (b0 * b1)) (mul_pos ha0 ha1)
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  obtain ⟨R, hR⟩ := lowSeparatedIntegrand_eq_photon_add_cusp C Ω hΩc X Y hX hY
  refine ⟨R, fun {ι} _ u hu => ?_⟩
  rw [markedPhysicalProbe_low_separated η C D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs X Y Z hX hY hZ]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  exact hR W0 W1 (markedRows η C D Z) v u hu

/-- The low photon + cusp integral of one marked probe, for a support set `R` and a photon family `u`. -/
def lowPC (η : HeckeFamily.Character) (C : CalibrationData) (D : Id) (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ)
    (X Y Z : ℝ) (R : Finset O) {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) : ℂ :=
  (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
    ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) *
      ∑ σ : RayRing,
        ((∑ c, ⟪ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v, u σ c⟫_ℂ *
              ⟪u σ c, rowVec R (markedRows η C D Z) σ⟫_ℂ) +
          ⟪ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v -
              photon (u σ) (ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v),
            rowVec R (markedRows η C D Z) σ - photon (u σ) (rowVec R (markedRows η C D Z) σ)⟫_ℂ)

/-- **OpenAI's compensated tuple, through the photon.** Each sub-tuple `J` of the slot primes contributes its marked probe at
the rescaled scales, and each of those splits exactly into photon + cusp. -/
theorem compensatedTuple_photon_cusp {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (p : Fin K → O) (hp : ∀ i, p i ≠ 0)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ R : Finset (Fin K) → Finset O, ∀ {ι : Type*} [Fintype ι]
      (u : (J : Finset (Fin K)) → RayRing → ι → EuclideanSpace ℂ (R J)),
      (∀ J σ, Orthonormal ℂ (u J σ)) →
      compensatedTuple η C W0 W1 p X Y Z =
        ∑ J ∈ (Finset.univ : Finset (Fin K)).powerset,
          (-1 : ℂ) ^ J.card * ((elementNorm (∏ i ∈ J, p i) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
            star (HeckeFamily.elementCoeff η (∏ i ∈ Finset.univ \ J, p i)) *
            lowPC η C (Ideal.span {∏ i ∈ Finset.univ \ J, p i}) W0 W1 a0 b0 a1 b1
              (X / elementNorm (∏ i ∈ J, p i)) (Y / elementNorm (∏ i ∈ J, p i))
              (Z * elementNorm (∏ i ∈ Finset.univ \ J, p i)) (R J) (u J) := by
  have hq : ∀ J : Finset (Fin K), 0 < elementNorm (∏ i ∈ J, p i) := fun J =>
    elementNorm_pos _ (Finset.prod_ne_zero_iff.mpr fun i _ => hp i)
  have hm := fun J : Finset (Fin K) =>
    markedPhysicalProbe_photon_cusp η C (Ideal.span {∏ i ∈ Finset.univ \ J, p i}) W0 W1 a0 b0 a1 b1
      ha0 ha1 hW0 hW1 hWs (X / elementNorm (∏ i ∈ J, p i)) (Y / elementNorm (∏ i ∈ J, p i))
      (Z * elementNorm (∏ i ∈ Finset.univ \ J, p i)) (div_pos hX (hq J)) (div_pos hY (hq J))
      (mul_pos hZ (hq _))
  refine ⟨fun J => Classical.choose (hm J), fun {ι} _ u hu => ?_⟩
  unfold compensatedTuple ProbeCompensation.tupleOperation
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  exact Classical.choose_spec (hm J) (u J) (hu J)

/-- The slot sum of photon + cusp integrals, OpenAI's compensated probe written through the photon. -/
def compPC {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ)
    (slotPrimes : Fin K → Finset O) (slotWindow : Fin K → ℝ → ℂ) (slotScale : Fin K → ℝ) (X Y Z : ℝ)
    (R : ((i : Fin K) → {a : O // a ∈ slotPrimes i}) → Finset (Fin K) → Finset O) {ι : Type*} [Fintype ι]
    (u : (t : (i : Fin K) → {a : O // a ∈ slotPrimes i}) → (J : Finset (Fin K)) →
      RayRing → ι → EuclideanSpace ℂ (R t J)) : ℂ :=
  ∑ t : ((i : Fin K) → {a : O // a ∈ slotPrimes i}),
    (∏ i : Fin K, slotWindow i (elementNorm (t i).val / slotScale i)) *
    ∑ J ∈ (Finset.univ : Finset (Fin K)).powerset,
      (-1 : ℂ) ^ J.card * ((elementNorm (∏ i ∈ J, (t i).val) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
        star (HeckeFamily.elementCoeff η (∏ i ∈ Finset.univ \ J, (t i).val)) *
        lowPC η C (Ideal.span {∏ i ∈ Finset.univ \ J, (t i).val}) W0 W1 a0 b0 a1 b1
          (X / elementNorm (∏ i ∈ J, (t i).val)) (Y / elementNorm (∏ i ∈ J, (t i).val))
          (Z * elementNorm (∏ i ∈ Finset.univ \ J, (t i).val)) (R t J) (u t J)

/-- **OpenAI's compensated physical probe, through the photon.** The slot sum of compensated tuples, each split exactly. -/
theorem compensatedPhysicalProbe_photon_cusp {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (slotPrimes : Fin K → Finset O) (hslot : ∀ i, ∀ a ∈ slotPrimes i, a ≠ 0)
    (slotWindow : Fin K → ℝ → ℂ) (slotScale : Fin K → ℝ)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    ∃ R : ((i : Fin K) → {a : O // a ∈ slotPrimes i}) → Finset (Fin K) → Finset O,
      ∀ {ι : Type*} [Fintype ι]
      (u : (t : (i : Fin K) → {a : O // a ∈ slotPrimes i}) → (J : Finset (Fin K)) →
        RayRing → ι → EuclideanSpace ℂ (R t J)),
      (∀ t J σ, Orthonormal ℂ (u t J σ)) →
      compensatedPhysicalProbe η C W0 W1 slotPrimes slotWindow slotScale X Y Z =
        ∑ t : ((i : Fin K) → {a : O // a ∈ slotPrimes i}),
          (∏ i : Fin K, slotWindow i (elementNorm (t i).val / slotScale i)) *
          ∑ J ∈ (Finset.univ : Finset (Fin K)).powerset,
            (-1 : ℂ) ^ J.card * ((elementNorm (∏ i ∈ J, (t i).val) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
              star (HeckeFamily.elementCoeff η (∏ i ∈ Finset.univ \ J, (t i).val)) *
              lowPC η C (Ideal.span {∏ i ∈ Finset.univ \ J, (t i).val}) W0 W1 a0 b0 a1 b1
                (X / elementNorm (∏ i ∈ J, (t i).val)) (Y / elementNorm (∏ i ∈ J, (t i).val))
                (Z * elementNorm (∏ i ∈ Finset.univ \ J, (t i).val)) (R t J) (u t J) := by
  have hm := fun t : ((i : Fin K) → {a : O // a ∈ slotPrimes i}) =>
    compensatedTuple_photon_cusp η C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs (fun i => (t i).val)
      (fun i => hslot i _ (t i).2) X Y Z hX hY hZ
  refine ⟨fun t => Classical.choose (hm t), fun {ι} _ u hu => ?_⟩
  unfold compensatedPhysicalProbe
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  exact Classical.choose_spec (hm t) (u t) (hu t)

/-- The slot primes of OpenAI's contract probe at scale `Z`. -/
def sourceSlots {Δ : ℝ} {D : SevenEighths.Parameters.HighData Δ}
    (F : SevenEighths.ProbeFinalAssembly.SourceData D) (Z : ℝ) : Fin D.N → Finset O :=
  fun j => canonicalSlotSupport (ProbeRaySlots.pool (RayQuotient.identityClass F.modulus ⊤) F.S 1 2 (Z ^ (D.ell j)))

/-- **OpenAI's contract probe, through the photon.** The `J` with which OpenAI fills its contract
(`SourceData.probe`, `common_probe_of_chosen_moments`) is the exact slot sum of photon + cusp integrals, divided by OpenAI's
normalization `N` (which does not depend on the photon families). The slot primes are nonzero by OpenAI's `pool_supported` and
`canonicalSlotSupport_nonzero`. -/
theorem sourceProbe_photon_cusp {Δ : ℝ} {D : SevenEighths.Parameters.HighData Δ}
    (F : SevenEighths.ProbeFinalAssembly.SourceData D) (η : HeckeFamily.Character) {Z : ℝ} (hZ : 0 < Z) :
    ∃ N : ℂ, ∃ R : ((i : Fin D.N) → {a : O // a ∈ sourceSlots F Z i}) → Finset (Fin D.N) → Finset O,
      ∀ {ι : Type*} [Fintype ι]
      (u : (t : (i : Fin D.N) → {a : O // a ∈ sourceSlots F Z i}) → (J : Finset (Fin D.N)) →
        RayRing → ι → EuclideanSpace ℂ (R t J)),
      (∀ t J σ, Orthonormal ℂ (u t J σ)) →
      F.probe η Z = compPC η (calibrationForSet F.S F.maximal) F.W F.W 1 2 1 2 (sourceSlots F Z)
        (fun _ y => (F.w y : ℂ)) (fun j => Z ^ (D.ell j)) (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z R u / N := by
  have hslot : ∀ j, ∀ a ∈ sourceSlots F Z j, a ≠ 0 := fun j a ha =>
    canonicalSlotSupport_nonzero _ (ProbeRaySlots.pool_supported _ F.S F.exclusions 1 2 _) a ha
  have hW0 : Function.support (F.W : ℝ → ℂ) ⊆ Set.Icc 1 2 := F.complex_support
  obtain ⟨R, hR⟩ := compensatedPhysicalProbe_photon_cusp η (calibrationForSet F.S F.maximal) F.W F.W 1 2 1 2
    one_pos one_pos hW0 hW0 (F.W.smooth ⊤) (sourceSlots F Z) hslot (fun _ y => (F.w y : ℂ))
    (fun j => Z ^ (D.ell j)) (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z (Real.rpow_pos_of_pos hZ _)
    (Real.rpow_pos_of_pos hZ _) hZ
  refine ⟨?N, R, fun {ι} _ u hu => ?_⟩
  swap
  unfold SevenEighths.ProbeFinalAssembly.SourceData.probe SevenEighths.ProbeFinalAssembly.normalizedProbe
  simp only []
  rw [show (fun j => canonicalSlotSupport (ProbeRaySlots.pool (RayQuotient.identityClass F.modulus ⊤) F.S 1 2
      (Z ^ (D.ell j)))) = sourceSlots F Z from rfl, hR u hu]
  rfl

end Bridge.ContractProbe

end

end OAI

#print axioms OAI.Bridge.ContractProbe.markedPhysicalProbe_photon_cusp
#print axioms OAI.Bridge.ContractProbe.compensatedTuple_photon_cusp
#print axioms OAI.Bridge.ContractProbe.compensatedPhysicalProbe_photon_cusp
#print axioms OAI.Bridge.ContractProbe.sourceProbe_photon_cusp
