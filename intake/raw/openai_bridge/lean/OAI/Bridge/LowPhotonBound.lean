import OAI.Bridge.LowPhotonCauchy

/-!
# OpenAI's low integrand through the exact photon split, with the inputs named (2026-10-20)

`LowPhotonCauchy.lowSeparatedIntegrand_photon_cauchy` is OpenAI's low Cauchy–Schwarz step with Tom's exact
split. Here it is combined with `GramPhotonSplit` into a bound on OpenAI's separated low integrand, with the inputs
stated per ray class `σ` in OpenAI's own vectors (`ampVec`: weighted Gauss amplitude; `rowVec`: cubic-theta row):

* `hcusp σ`: `‖A_σ − P A_σ‖² ≤ D_σ`. The Gram with the sextic photons removed. OpenAI's zero mode
  (`lowGramZeroMode`) and non-exceptional block (`original_energy_nonzero_bound`, first term) are the candidate
  majorant. The lemma once hoped for here is false (2026-10-23): it said the exceptional block of `gaussEnergy`
  is the Gram matrix of the photon projection, `K_exc(i, j) = ⟪P row_i, P row_j⟫`. A photon Gram is PSD. OpenAI's
  exceptional block (`canonicalLatticeBlock`) couples the two columns through `shellProfile`'s
  `Û(T/(xy))` (`U = lowGaussMajorant`), `jointFixed`'s `sexticReciprocityPhase`, and `localExtension`. The
  archimedean kernel alone is indefinite at every `T > 0` (min/max eigenvalue down to `−4.5` on `x, y ∈ [1, 2]`;
  side notes `euler_half/kernel_psd.py`). That is at **fixed time** `v`. Over time (after `∫ dv`, through
  `∫ mellin W₀(iv) λ^{iv} dv = 2π W₀(1/λ)`) the kernel becomes `π∫ W₀(s/x)W₀(s/y)U(s)J₀(2π√(Ts/(xy))) ds`. It is
  PSD where `J₀ > 0` and nearly negative-definite where `J₀ < 0`. Its positive spectrum decays fast: outside the top
  `r = 5` directions the positive mass is `≤ 1.6·10⁻²` of the top eigenvalue (`kernel_time_decay.py`). Complex time
  `v → v + iτ` is a congruence and changes nothing. So the photon split belongs **after** the time integral, at
  `lowSeparatedIntegral_actual_gram`, with a small photon family per exceptional class.
* `hph σ`: `Σ_e |⟪χ_e, A_σ⟫|² ≤ D_σ X_σ`. The photon energy. OpenAI's
  `exceptional_frequency_weighted_sum` counts `≈ H^{1/6}` sextic classes, so `X = P^{1/6}`.
* `hrow σ`: `‖B_σ‖² ≤ R_σ`. OpenAI's row norm (lem:probe-row-norm).
* `hrowph σ`: `Σ_e |⟪χ_e, B_σ⟫|² ≤ ρ_σ R_σ`. **The new input κ:** the cubic-theta rows twisted by the sextic
  photon characters (`ρ = Z^{−κ}`). OpenAI's reflection analysis gives these twists no main term.

`lowSeparatedIntegrand_le_of_photon_split` (**proved**): under these,
`‖integrand‖ ≤ ‖Ŵ₀‖ · Σ_σ √(D_σ R_σ) (√(X_σ ρ_σ) + 1)`. With `X = P^{1/6} = Z^{b/6}` and `ρ = Z^{−κ}`, the factor
`√(Xρ) + 1` is `Z^{max(0, b/12 − κ/2)}` up to a constant. This is OpenAI's `b/12` loss, removed when `κ ≥ b/6`.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical

namespace Bridge.LowPhotonBound
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy RayFourExpansion
local notation "O" => ActualEisensteinCubic.O

/-- **OpenAI's separated low integrand, bounded through the exact photon split.** -/
theorem lowSeparatedIntegrand_le_of_photon_split (C : CalibrationData) (Ω : ℝ → ℂ)
    (hΩc : HasCompactSupport Ω) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ R : Finset O, ∀ W0 W1 : ℝ → ℂ, ∀ B : RayRing → O → ℂ, ∀ v : ℝ,
      ∀ {ι : Type} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R), (∀ σ, Orthonormal ℂ (u σ)) →
      ∀ D Xp Rr ρ : RayRing → ℝ, (∀ σ, 0 ≤ D σ) → (∀ σ, 0 ≤ Xp σ) → (∀ σ, 0 ≤ Rr σ) → (∀ σ, 0 ≤ ρ σ) →
      (∀ σ, ‖ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v)‖ ^ 2 ≤ D σ) →
      (∀ σ, ∑ c, ‖⟪u σ c, ampVec C Ω W1 X Y R σ v⟫_ℂ‖ ^ 2 ≤ D σ * Xp σ) →
      (∀ σ, ‖rowVec R B σ‖ ^ 2 ≤ Rr σ) →
      (∀ σ, ∑ c, ‖⟪u σ c, rowVec R B σ⟫_ℂ‖ ^ 2 ≤ ρ σ * Rr σ) →
      ‖lowSeparatedIntegrand C W0 W1 Ω X Y B v‖ ≤
        ‖mellin W0 ((v : ℂ) * Complex.I)‖ *
          ∑ σ : RayRing, Real.sqrt (D σ * Rr σ) * (Real.sqrt (Xp σ * ρ σ) + 1) := by
  obtain ⟨R, hR⟩ := lowSeparatedIntegrand_photon_cauchy C Ω hΩc X Y hX hY
  refine ⟨R, ?_⟩
  intro W0 W1 B v ι _ u hu D Xp Rr ρ hD hXp hRr hρ hcusp hph hrow hrowph
  refine (hR W0 W1 B v u hu).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_)
    (norm_nonneg _))
  have hBc : ‖rowVec R B σ - photon (u σ) (rowVec R B σ)‖ ^ 2 ≤ Rr σ := by
    rw [norm_sq_cusp (hu σ)]
    linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => sq_nonneg ‖⟪u σ c, rowVec R B σ⟫_ℂ‖,
      hrow σ]
  have e1 : Real.sqrt (∑ c, ‖⟪u σ c, ampVec C Ω W1 X Y R σ v⟫_ℂ‖ ^ 2) *
      Real.sqrt (∑ c, ‖⟪u σ c, rowVec R B σ⟫_ℂ‖ ^ 2) ≤
      Real.sqrt (D σ * Xp σ) * Real.sqrt (ρ σ * Rr σ) :=
    mul_le_mul (Real.sqrt_le_sqrt (hph σ)) (Real.sqrt_le_sqrt (hrowph σ)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have e2 : ‖ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v)‖ *
      ‖rowVec R B σ - photon (u σ) (rowVec R B σ)‖ ≤ Real.sqrt (D σ) * Real.sqrt (Rr σ) :=
    mul_le_mul (Real.le_sqrt_of_sq_le (hcusp σ)) (Real.le_sqrt_of_sq_le hBc) (norm_nonneg _)
      (Real.sqrt_nonneg _)
  have e3 : Real.sqrt (D σ * Xp σ) * Real.sqrt (ρ σ * Rr σ) =
      Real.sqrt (D σ * Rr σ) * Real.sqrt (Xp σ * ρ σ) := by
    rw [← Real.sqrt_mul (mul_nonneg (hD σ) (hXp σ)), ← Real.sqrt_mul (mul_nonneg (hD σ) (hRr σ))]
    congr 1; ring
  have e4 : Real.sqrt (D σ) * Real.sqrt (Rr σ) = Real.sqrt (D σ * Rr σ) := (Real.sqrt_mul (hD σ) _).symm
  calc _ ≤ Real.sqrt (D σ * Xp σ) * Real.sqrt (ρ σ * Rr σ) + Real.sqrt (D σ) * Real.sqrt (Rr σ) :=
        add_le_add e1 e2
    _ = _ := by rw [e3, e4]; ring

end Bridge.LowPhotonBound

end

end OAI

#print axioms OAI.Bridge.LowPhotonBound.lowSeparatedIntegrand_le_of_photon_split
