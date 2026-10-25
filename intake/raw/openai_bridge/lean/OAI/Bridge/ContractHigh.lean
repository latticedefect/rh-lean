import OAI.Bridge.ContractProbe
import OAI.Bridge.JoinUp
import OAI.NumberTheory.DirichletL.Detector.PrincipalPhysical
import OAI.NumberTheory.DirichletL.Detector.RayPoolDisjoint

/-!
# The high side of OpenAI's contract probe, for `K` slots, through the photon (2026-10-21)

`ContractProbe.sourceProbe_photon_cusp` wrote the **low** side of OpenAI's contract probe `J = F.probe η` (the `J` of
`common_probe_of_chosen_moments`) as the slot sum of photon + cusp integrals. `JoinUp.probe_joined` joined low and high
for the slotless probe (`K = 0`). This file does the **high** side for the actual `K = D.N` slots, and joins the two.

* `compensatedPhysicalProbe_high_photon` (**proved**, any `K`, any prime pools): OpenAI's pool split
  (`compensatedPhysicalProbe_principal_pool_split`), principal row + free rows `u ≠ 1`, with **every** principal row
  rewritten through the photon target (`PrincipalPhoton.principalRowIntegral_eq_photon`):
  `photonTargetEta0.L (6z) · E_S(6z) · photonTargetEta0.L (w) · E_S(w)`, `photonTargetEta0.L = L(η₀) = ζ · L(χ₋₃)`.
  The rewrite needs each tuple's primes distinct (`hinj`) and outside `S`.
* `sourceProbe_eq` (**rfl**): `F.probe η Z = compensatedPhysicalProbe (canonicalSlotSupport ∘ sourcePools) / sourceNorm`.
* `sourceProbe_high_photon` (**proved**): OpenAI's contract probe = (photon principal + free rows) / `sourceNorm`.
  Pool primes lie outside `S` by `mem_pool`.
* `sourceProbe_high_photon_eventually` (**proved**): the same for all large `Z`, with distinctness from OpenAI's
  `power_pool_tuples_eventually_injective` and `D.slots_injective`. This is the regime the contract's `IsBigO` reads.
* `sourceProbe_joined` / `sourceProbe_joined_eventually` (**proved**): **low = high on the contract probe**, for every
  orthonormal photon family: the slot sum of low photon + cusp integrals (`compPC`) equals the slot sum of photon
  principal rows plus the free rows. This is `JoinUp.probe_joined` for `K = D.N`, on the object OpenAI's contract uses.

Untouched: the contract's bounds. OpenAI compares the principal sum with `sourceResidueIntegral`
(`physical_principal_residue_remainder`); with this file that comparison is a statement about the photon principal rows.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory CompletedGauss Filter

namespace Bridge.ContractHigh
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy Bridge.ProbeBraid
open Bridge.PrincipalPhoton Bridge.PhotonEta0 Bridge.Hurwitz Bridge.ContractProbe
open RayFourExpansion CanonicalQuadraticSieve ProbeCompleted ProbeMellinBoundary
open HeckeInverseAmplification SevenEighths.PrincipalMellinResidues SevenEighths.ProbeFiniteProductBounds
open SevenEighths.ProbeRaySlots SevenEighths.PrincipalSignalComparison SevenEighths.ProbePrincipalResidueActual
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- **The photon principal row** of a prime tuple: OpenAI's principal row with both trivial-character `L`-factors written
through the photon target, times the Euler factors at `S` (the right side of `principalRowIntegral_eq_photon`). -/
def photonPrincipal (η : HeckeFamily.Character) (S : Finset Id) (hS : SourceExclusions S) {K : ℕ}
    (P : Fin K → ProbePhysical.PrimeIdeal) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) : ℂ :=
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
        ((3:ℂ)+t.2*Complex.I)) ∂heightMeasure

/-- **The high side for `K` slots, through the photon.** OpenAI's pool split of the compensated probe, with every
principal row written through the photon target. -/
theorem compensatedPhysicalProbe_high_photon {K : ℕ} (η : HeckeFamily.Character)
    (S : Finset Id) (hS : SourceExclusions S) (hmax : ∀ P ∈ S, P.IsMaximal)
    (T : Fin K → Finset ProbePhysical.PrimeIdeal) (hTS : ∀ i P, P ∈ T i → P.val ∉ S)
    (hinj : ∀ P : (∀ i, T i), Function.Injective (fun i => (P i).val))
    (W : Fin K → ℝ → ℂ) (Yp : Fin K → ℝ)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
      (fun i => canonicalSlotSupport (T i)) W Yp X Y Z =
      (∑ P : (∀ i, T i), (∏ i, W i ((Ideal.absNorm (P i).val.val : ℝ) / Yp i)) *
        photonPrincipal η S hS (fun i => (P i).val) W0 W1 X Y Z) +
      ∑' u : FreeRow, if u = principalFreeRow then 0 else
        ∑ P : (∀ i, T i), (∏ i, W i ((Ideal.absNorm (P i).val.val : ℝ) / Yp i)) *
          rowIntegral η S (calibrationForSet S hmax) (fun i => primaryGenerator (P i).val.val)
            W0 W1 X Y Z u := by
  have hT : ∀ i P, P ∈ T i → Supported P.val := fun i P hP =>
    outside_prime_supported S hS.bad P (hTS i P hP)
  rw [ProbePrincipalPhysical.compensatedPhysicalProbe_principal_pool_split η S hS hmax T hT W Yp W0 W1
    a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ, ProbePrincipalPhysical.finitePhysicalRows_principal]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  exact principalRowIntegral_eq_photon η S hS (fun i => (P i).val) (hinj P)
    (fun i => hTS i _ (P i).property) W0 W1 X Y Z

section Source
variable {Δ : ℝ} {D : SevenEighths.Parameters.HighData Δ} (F : SevenEighths.ProbeFinalAssembly.SourceData D)

/-- The slot pools of OpenAI's contract probe at scale `Z`. -/
def sourcePools (Z : ℝ) : Fin D.N → Finset ProbePhysical.PrimeIdeal :=
  fun j => pool (RayQuotient.identityClass F.modulus ⊤) F.S 1 2 (Z ^ (D.ell j))

/-- OpenAI's normalization of the contract probe. -/
def sourceNorm (Z : ℝ) : ℂ :=
  sourceResidueConstant F.W F.W F.modulus *
    (Probe.principalScalar Finset.univ Z (1/6)
      (slotMass (sourcePools F Z) (residueWeights (fun _ => F.w) (fun j => Z ^ (D.ell j)))) : ℂ)

/-- OpenAI's contract probe, unfolded. -/
theorem sourceProbe_eq (η : HeckeFamily.Character) (Z : ℝ) :
    F.probe η Z =
      compensatedPhysicalProbe η (calibrationForSet F.S F.maximal) F.W F.W
        (fun j => canonicalSlotSupport (sourcePools F Z j)) (fun _ y => (F.w y : ℂ)) (fun j => Z ^ (D.ell j))
        (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z / sourceNorm F Z :=
  rfl

theorem sourcePools_outside (Z : ℝ) : ∀ j P, P ∈ sourcePools F Z j → P.val ∉ F.S := fun _ P hP =>
  ((mem_pool _ F.S 1 2 _ P).mp hP).2.2.2

/-- **OpenAI's contract probe, high side, through the photon**: photon principal rows + free rows, over `sourceNorm`. -/
theorem sourceProbe_high_photon (η : HeckeFamily.Character) {Z : ℝ} (hZ : 0 < Z)
    (hinj : ∀ P : (∀ j, sourcePools F Z j), Function.Injective (fun j => (P j).val)) :
    F.probe η Z =
      ((∑ P : (∀ j, sourcePools F Z j),
          (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
          photonPrincipal η F.S F.exclusions (fun j => (P j).val) F.W F.W
            (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z) +
        ∑' u : FreeRow, if u = principalFreeRow then 0 else
          ∑ P : (∀ j, sourcePools F Z j),
            (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
            rowIntegral η F.S (calibrationForSet F.S F.maximal) (fun j => primaryGenerator (P j).val.val)
              F.W F.W (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z u) / sourceNorm F Z := by
  rw [sourceProbe_eq, compensatedPhysicalProbe_high_photon η F.S F.exclusions F.maximal (sourcePools F Z)
    (sourcePools_outside F Z) hinj _ _ F.W F.W 1 2 1 2 one_pos one_pos F.complex_support F.complex_support
    _ _ Z (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) hZ]

/-- The pools' tuples are eventually distinct (OpenAI's `power_pool_tuples_eventually_injective`). -/
theorem sourcePools_eventually_injective :
    ∀ᶠ Z : ℝ in atTop, ∀ P : (∀ j, sourcePools F Z j), Function.Injective (fun j => (P j).val) :=
  power_pool_tuples_eventually_injective (RayQuotient.identityClass F.modulus ⊤) F.S (fun _ => 1) (fun _ => 2)
    D.ell (fun _ => one_pos) (fun _ => by norm_num) D.slots_injective

/-- **The high side through the photon, for all large `Z`**: the regime OpenAI's contract reads. -/
theorem sourceProbe_high_photon_eventually (η : HeckeFamily.Character) :
    ∀ᶠ Z : ℝ in atTop, F.probe η Z =
      ((∑ P : (∀ j, sourcePools F Z j),
          (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
          photonPrincipal η F.S F.exclusions (fun j => (P j).val) F.W F.W
            (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z) +
        ∑' u : FreeRow, if u = principalFreeRow then 0 else
          ∑ P : (∀ j, sourcePools F Z j),
            (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
            rowIntegral η F.S (calibrationForSet F.S F.maximal) (fun j => primaryGenerator (P j).val.val)
              F.W F.W (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z u) / sourceNorm F Z := by
  filter_upwards [sourcePools_eventually_injective F, eventually_gt_atTop 0] with Z hinj hZ
  exact sourceProbe_high_photon F η hZ hinj

/-- **Low = high on OpenAI's contract probe**, `K = D.N` slots: the slot sum of low photon + cusp integrals equals the
slot sum of photon principal rows plus the free rows, for every orthonormal photon family. -/
theorem sourceProbe_joined (η : HeckeFamily.Character) {Z : ℝ} (hZ : 0 < Z)
    (hinj : ∀ P : (∀ j, sourcePools F Z j), Function.Injective (fun j => (P j).val)) :
    ∃ R : ((i : Fin D.N) → {a : O // a ∈ sourceSlots F Z i}) → Finset (Fin D.N) → Finset O,
      ∀ {ι : Type*} [Fintype ι]
      (u : (t : (i : Fin D.N) → {a : O // a ∈ sourceSlots F Z i}) → (J : Finset (Fin D.N)) →
        RayRing → ι → EuclideanSpace ℂ (R t J)),
      (∀ t J σ, Orthonormal ℂ (u t J σ)) →
      compPC η (calibrationForSet F.S F.maximal) F.W F.W 1 2 1 2 (sourceSlots F Z)
          (fun _ y => (F.w y : ℂ)) (fun j => Z ^ (D.ell j)) (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z R u =
        (∑ P : (∀ j, sourcePools F Z j),
            (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
            photonPrincipal η F.S F.exclusions (fun j => (P j).val) F.W F.W
              (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z) +
          ∑' u : FreeRow, if u = principalFreeRow then 0 else
            ∑ P : (∀ j, sourcePools F Z j),
              (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
              rowIntegral η F.S (calibrationForSet F.S F.maximal) (fun j => primaryGenerator (P j).val.val)
                F.W F.W (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z u := by
  have hslot : ∀ j, ∀ a ∈ sourceSlots F Z j, a ≠ 0 := fun j a ha =>
    canonicalSlotSupport_nonzero _ (pool_supported _ F.S F.exclusions 1 2 _) a ha
  obtain ⟨R, hR⟩ := compensatedPhysicalProbe_photon_cusp η (calibrationForSet F.S F.maximal) F.W F.W 1 2 1 2
    one_pos one_pos F.complex_support F.complex_support (F.W.smooth ⊤) (sourceSlots F Z) hslot
    (fun _ y => (F.w y : ℂ)) (fun j => Z ^ (D.ell j)) (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) hZ
  refine ⟨R, fun {ι} _ u hu => ?_⟩
  have hhigh := compensatedPhysicalProbe_high_photon η F.S F.exclusions F.maximal (sourcePools F Z)
    (sourcePools_outside F Z) hinj (fun _ y => (F.w y : ℂ)) (fun j => Z ^ (D.ell j)) F.W F.W 1 2 1 2
    one_pos one_pos F.complex_support F.complex_support (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) hZ
  exact (hR u hu).symm.trans hhigh

/-- **Low = high on the contract probe, for all large `Z`.** -/
theorem sourceProbe_joined_eventually (η : HeckeFamily.Character) :
    ∀ᶠ Z : ℝ in atTop,
    ∃ R : ((i : Fin D.N) → {a : O // a ∈ sourceSlots F Z i}) → Finset (Fin D.N) → Finset O,
      ∀ {ι : Type*} [Fintype ι]
      (u : (t : (i : Fin D.N) → {a : O // a ∈ sourceSlots F Z i}) → (J : Finset (Fin D.N)) →
        RayRing → ι → EuclideanSpace ℂ (R t J)),
      (∀ t J σ, Orthonormal ℂ (u t J σ)) →
      compPC η (calibrationForSet F.S F.maximal) F.W F.W 1 2 1 2 (sourceSlots F Z)
          (fun _ y => (F.w y : ℂ)) (fun j => Z ^ (D.ell j)) (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z R u =
        (∑ P : (∀ j, sourcePools F Z j),
            (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
            photonPrincipal η F.S F.exclusions (fun j => (P j).val) F.W F.W
              (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z) +
          ∑' u : FreeRow, if u = principalFreeRow then 0 else
            ∑ P : (∀ j, sourcePools F Z j),
              (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
              rowIntegral η F.S (calibrationForSet F.S F.maximal) (fun j => primaryGenerator (P j).val.val)
                F.W F.W (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z u := by
  filter_upwards [sourcePools_eventually_injective F, eventually_gt_atTop 0] with Z hinj hZ
  exact sourceProbe_joined F η hZ hinj

end Source

end Bridge.ContractHigh

end

end OAI

#print axioms OAI.Bridge.ContractHigh.compensatedPhysicalProbe_high_photon
#print axioms OAI.Bridge.ContractHigh.sourceProbe_high_photon_eventually
#print axioms OAI.Bridge.ContractHigh.sourceProbe_joined_eventually
