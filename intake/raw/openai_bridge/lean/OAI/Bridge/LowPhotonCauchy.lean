import OAI.NumberTheory.DirichletL.Detector.LowCauchy
import OAI.Bridge.GramPhotonSplit

/-!
# The photon split inside OpenAI's low Cauchy–Schwarz step (2026-10-20)

OpenAI's `ProbePhysical.lowSeparatedIntegrand_cauchy` bounds the separated low integrand by
`‖Ŵ₀‖·Σ_σ √(Σ_{m∈R}|A_σ(m)|²)·√(Σ_{m∈R}|B_σ(m)|²)`: Cauchy–Schwarz per ray class `σ` on a finite set
`R ⊂ 𝒪`. Here the same integrand is bounded with `GramPhotonSplit` in place of Cauchy–Schwarz. For any
orthonormal photon family `u σ` in `ℓ²(R)` (the sextic characters on the exceptional classes):

`‖integrand‖ ≤ ‖Ŵ₀‖·Σ_σ [√(photon energy of A_σ)·√(photon energy of B_σ) + ‖A_σ − P A_σ‖·‖B_σ − P B_σ‖]`.

The weighted amplitude `A_σ(m) = w(m)·A(m)` is OpenAI's `lowNumeratorWeight · lowRayAmplitude`, and
`B_σ(m)` is the row. This is `lowSeparatedIntegrand_photon_cauchy`, sorry-free. Next is the Gram:
`‖A_σ − P A_σ‖²` is OpenAI's Gram with the exceptional (photon) energy removed exactly (`norm_sq_cusp`).
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical

namespace Bridge.LowPhotonCauchy
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit RayFourExpansion
local notation "O" => ActualEisensteinCubic.O

/-- The weighted low amplitude of ray class `σ` as a vector of `ℓ²(R)` (conjugated, so the pairing is the
bilinear sum `Σ_m w A B`). -/
def ampVec (C : CalibrationData) (Ω : ℝ → ℂ) (W1 : ℝ → ℂ) (X Y : ℝ) (R : Finset O) (σ : RayRing)
    (v : ℝ) : EuclideanSpace ℂ R :=
  WithLp.toLp 2 fun m : R => conj (lowNumeratorWeight C Ω X Y m v * lowRayAmplitude C W1 Y σ m v)

/-- The row of ray class `σ` as a vector of `ℓ²(R)`. -/
def rowVec (R : Finset O) (B : RayRing → O → ℂ) (σ : RayRing) : EuclideanSpace ℂ R :=
  WithLp.toLp 2 fun m : R => B σ m

theorem inner_ampVec_rowVec (C : CalibrationData) (Ω W1 : ℝ → ℂ) (X Y : ℝ) (R : Finset O)
    (B : RayRing → O → ℂ) (σ : RayRing) (v : ℝ) :
    ⟪ampVec C Ω W1 X Y R σ v, rowVec R B σ⟫_ℂ =
      ∑ m ∈ R, lowNumeratorWeight C Ω X Y m v * lowRayAmplitude C W1 Y σ m v * B σ m := by
  rw [PiLp.inner_apply]
  simp only [ampVec, rowVec, RCLike.inner_apply, Complex.conj_conj]
  rw [← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [mul_comm]

/-- **OpenAI's low Cauchy–Schwarz step with the exact photon split.** -/
theorem lowSeparatedIntegrand_photon_cauchy (C : CalibrationData) (Ω : ℝ → ℂ)
    (hΩc : HasCompactSupport Ω) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ R : Finset O, ∀ W0 W1 : ℝ → ℂ, ∀ B : RayRing → O → ℂ, ∀ v : ℝ,
      ∀ {ι : Type} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R), (∀ σ, Orthonormal ℂ (u σ)) →
      ‖lowSeparatedIntegrand C W0 W1 Ω X Y B v‖ ≤
        ‖mellin W0 ((v : ℂ) * Complex.I)‖ *
          ∑ σ : RayRing,
            (Real.sqrt (∑ c, ‖⟪u σ c, ampVec C Ω W1 X Y R σ v⟫_ℂ‖ ^ 2) *
                Real.sqrt (∑ c, ‖⟪u σ c, rowVec R B σ⟫_ℂ‖ ^ 2) +
              ‖ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v)‖ *
                ‖rowVec R B σ - photon (u σ) (rowVec R B σ)‖) := by
  obtain ⟨R, hR⟩ := lowNumeratorWeight_common_support C Ω hΩc X Y hX hY
  refine ⟨R, ?_⟩
  intro W0 W1 B v ι _ u hu
  have he : lowSeparatedIntegrand C W0 W1 Ω X Y B v =
      mellin W0 ((v : ℂ) * Complex.I) *
        ∑ σ : RayRing, ∑ m ∈ R, lowNumeratorWeight C Ω X Y m v * lowRayAmplitude C W1 Y σ m v * B σ m := by
    unfold lowSeparatedIntegrand
    change mellin W0 ((v : ℂ) * Complex.I) *
      (∑' m : O, lowNumeratorWeight C Ω X Y m v * ∑ σ : RayRing, lowRayAmplitude C W1 Y σ m v * B σ m) = _
    rw [tsum_eq_sum (s := R) (fun m hm => by rw [hR m hm v, zero_mul])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [he, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← inner_ampVec_rowVec C Ω W1 X Y R B σ v]
  exact norm_inner_le_split (hu σ) _ _

end Bridge.LowPhotonCauchy

end

end OAI

#print axioms OAI.Bridge.LowPhotonCauchy.lowSeparatedIntegrand_photon_cauchy
