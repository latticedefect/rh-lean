import OAI.Bridge.LowPhotonCauchy
import OAI.NumberTheory.DirichletL.Detector.CompensatedTriple
import OAI.NumberTheory.DirichletL.Detector.PrincipalSplit

/-!
# The braid: OpenAI's probe, low photon split = high principal split (2026-10-20)

OpenAI decomposes its physical probe (no slots, `K = 0`) exactly in two ways.

* **Low** (`markedPhysicalProbe_low_separated`): the probe is
  `(√(lowPhysicalScale C X Y))⁻¹ · (1/2π) · ∫ v, lowSeparatedIntegrand … v`, with rows
  `B σ m = correctedCompletedT C.excluded D (physicalRayRowMonoid η C σ m) gaussianCompletedProfile Z`.
  The physical probe is the `D = 1 = ⊤` case (`physicalProbe`, `compensatedTuple_zero`).
* **High** (`compensatedTuple_eq_row_triple`, `compensatedRowTripleIntegral_principal_split`): the same
  probe is the principal row integral plus the free rows `u ≠ 1`.

Inside the low integral, `lowSeparatedIntegrand_eq_photon_add_cusp` (proved here) writes the integrand as
`mellin W₀ (vI) · Σ_σ [Σ_c ⟪A_σ, u_σc⟫⟪u_σc, B_σ⟫ + ⟪A_σ − P A_σ, B_σ − P B_σ⟫]`, exactly, for any orthonormal
photon family `u σ` in `ℓ²(R)`. This is `GramPhotonSplit.inner_eq_photon_add_cusp` applied before
Cauchy–Schwarz.

`probe_braid` joins them: the low integral of the photon + cusp form equals the high principal + free
rows split, as one identity, for OpenAI's calibration `calibrationForSet S hS` under OpenAI's hypotheses on
`S`.

Window regularity: the high side takes `W₀ W₁ : SchwartzMap ℝ ℂ`; the low side needs `ContDiff ℝ ∞ W₀`, which
a Schwartz map has (`SchwartzMap.smooth`). No other hypothesis is added.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory CompletedGauss

namespace Bridge.ProbeBraid
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy
open RayFourExpansion CanonicalQuadraticSieve ProbeCompleted ProbeMellinBoundary
open HeckeInverseAmplification
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- OpenAI's low rows of the physical probe: `D = ⊤` (the physical probe is `markedPhysicalProbe` at
`D = 1 = ⊤`). -/
def probeRows (η : HeckeFamily.Character) (C : CalibrationData) (Z : ℝ) : RayRing → O → ℂ :=
  fun σ m => correctedCompletedT C.excluded ⊤ (physicalRayRowMonoid η C σ m) gaussianCompletedProfile Z

/-- **The low integrand as photon pairings**, before any split: on the common finite support `R`,
`integrand = mellin W₀ (vI) · Σ_σ ⟪A_σ, B_σ⟫`. -/
theorem lowSeparatedIntegrand_eq_inner (C : CalibrationData) (Ω : ℝ → ℂ)
    (hΩc : HasCompactSupport Ω) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ R : Finset O, ∀ W0 W1 : ℝ → ℂ, ∀ B : RayRing → O → ℂ, ∀ v : ℝ,
      lowSeparatedIntegrand C W0 W1 Ω X Y B v =
        mellin W0 ((v : ℂ) * Complex.I) *
          ∑ σ : RayRing, ⟪ampVec C Ω W1 X Y R σ v, rowVec R B σ⟫_ℂ := by
  obtain ⟨R, hR⟩ := lowNumeratorWeight_common_support C Ω hΩc X Y hX hY
  refine ⟨R, fun W0 W1 B v => ?_⟩
  simp_rw [inner_ampVec_rowVec]
  unfold lowSeparatedIntegrand
  change mellin W0 ((v : ℂ) * Complex.I) *
    (∑' m : O, lowNumeratorWeight C Ω X Y m v * ∑ σ : RayRing, lowRayAmplitude C W1 Y σ m v * B σ m) = _
  rw [tsum_eq_sum (s := R) (fun m hm => by rw [hR m hm v, zero_mul])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- **The equality version of the low photon split.** For any orthonormal photon family `u σ` in `ℓ²(R)`,
the separated low integrand is exactly `mellin W₀ (vI) · Σ_σ (photon_σ + cusp_σ)`, no cross term. -/
theorem lowSeparatedIntegrand_eq_photon_add_cusp (C : CalibrationData) (Ω : ℝ → ℂ)
    (hΩc : HasCompactSupport Ω) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ R : Finset O, ∀ W0 W1 : ℝ → ℂ, ∀ B : RayRing → O → ℂ, ∀ v : ℝ,
      ∀ {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R), (∀ σ, Orthonormal ℂ (u σ)) →
      lowSeparatedIntegrand C W0 W1 Ω X Y B v =
        mellin W0 ((v : ℂ) * Complex.I) *
          ∑ σ : RayRing,
            ((∑ c, ⟪ampVec C Ω W1 X Y R σ v, u σ c⟫_ℂ * ⟪u σ c, rowVec R B σ⟫_ℂ) +
              ⟪ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v),
                rowVec R B σ - photon (u σ) (rowVec R B σ)⟫_ℂ) := by
  obtain ⟨R, hR⟩ := lowSeparatedIntegrand_eq_inner C Ω hΩc X Y hX hY
  refine ⟨R, fun W0 W1 B v ι _ u hu => ?_⟩
  rw [hR W0 W1 B v]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => inner_eq_photon_add_cusp (hu σ) _ _

/-- **The braid.** OpenAI's physical probe (`K = 0`), written on the low side as the Mellin integral of
the exact photon + cusp split, equals its high-side principal + free-row split. -/
theorem probe_braid (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (hpS : ∀ P ∈ S, Prime P) (hbad : fixedBadPrimes ⊆ S) (hSne : S.Nonempty)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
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
      principalRowIntegral η S p W0 W1 X Y Z +
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u := by
  set C := calibrationForSet S hS
  set Ω : ℝ → ℂ := lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))
  have hΩc : HasCompactSupport Ω :=
    lowOuterCutoff_compact (a0 * a1) (max 1 (b0 * b1)) (mul_pos ha0 ha1)
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  obtain ⟨R, hR⟩ := lowSeparatedIntegrand_eq_photon_add_cusp C Ω hΩc X Y hX hY
  refine ⟨R, fun {ι} _ u hu => ?_⟩
  have hfun : (fun v : ℝ => mellin W0 ((v : ℂ) * Complex.I) *
      ∑ σ : RayRing,
        ((∑ c, ⟪ampVec C Ω W1 X Y R σ v, u σ c⟫_ℂ * ⟪u σ c, rowVec R (probeRows η C Z) σ⟫_ℂ) +
          ⟪ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v),
            rowVec R (probeRows η C Z) σ - photon (u σ) (rowVec R (probeRows η C Z) σ)⟫_ℂ)) =
      lowSeparatedIntegrand C W0 W1 Ω X Y (probeRows η C Z) :=
    funext fun v => (hR W0 W1 (probeRows η C Z) v u hu).symm
  rw [hfun]
  have hlow := markedPhysicalProbe_low_separated η C ⊤ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (W0.smooth ⊤) X Y Z hX hY hZ
  rw [show (lowSeparatedIntegrand C W0 W1 Ω X Y (probeRows η C Z)) =
      lowSeparatedIntegrand C W0 W1 (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y
        (fun σ m => correctedCompletedT C.excluded ⊤ (physicalRayRowMonoid η C σ m)
          gaussianCompletedProfile Z) from rfl, ← hlow, ← Ideal.one_eq_top]
  change physicalProbe η C W0 W1 X Y Z = _
  rw [← compensatedTuple_zero η C W0 W1 p X Y Z,
    compensatedTuple_eq_row_triple η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 p
      (fun i => i.elim0) X Y Z hX hY hZ,
    compensatedRowTripleIntegral_principal_split η S C p (fun i => i.elim0) W0 W1 a0 b0 a1 b1
      ha0 ha1 hW0 hW1 X Y Z hX hY hZ]

end Bridge.ProbeBraid

end

end OAI

#print axioms OAI.Bridge.ProbeBraid.lowSeparatedIntegrand_eq_inner
#print axioms OAI.Bridge.ProbeBraid.lowSeparatedIntegrand_eq_photon_add_cusp
#print axioms OAI.Bridge.ProbeBraid.probe_braid
