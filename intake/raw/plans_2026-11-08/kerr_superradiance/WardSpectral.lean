import Mathlib
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh

/-!
# The Ward step and the spectral (Källén–Lehmann) step

**Ward.** With `K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du`, differentiating under the integral gives
`∂ₛK_L(s) = ∫₀^L −e^{(1−s)u} du`; the identity `1 − P^{1−s} = −(s − 1) ∂ₛK_{log P}(s)` of the receipt
`2026-10-26_ward_identity` is then `ward_identity` below, stated with that integral (the differentiation under the integral
sign is not formalised here). It removes the photon pole: the level factor vanishes at `s = 1` (`ward_photon`).

**Spectral.** `SpectralPositivity`: at every level the Weil form on photon-free windows is `∫ ‖F g‖² dμ` for some measure and
some map `F`. It implies RH through the sealed `photonFree_iff_rh` (`rh_of_spectral`), and RH implies it (`spectral_of_rh`),
so it is equivalent to RH: the step carries no information unless `F` and `μ` are given independently of the sign.
-/

set_option autoImplicit false

open MeasureTheory Complex RH.Thesis RH.Thesis.PhotonFree

namespace RH.WardSpectral

/-- **The Ward identity**, with `∂ₛK_L(s)` written as `∫₀^L −e^{(1−s)u} du`:
`−(s − 1) ∫₀^L −e^{(1−s)u} du = 1 − e^{(1−s)L}`.
Proof path: the photon subtraction is exact: the level factor `1 − P^{1−s}` is the counterterm's derivative. -/
theorem ward_identity (L : ℝ) (s : ℂ) :
    -(s - 1) * ∫ u in (0 : ℝ)..L, -Complex.exp ((1 - s) * u) = 1 - Complex.exp ((1 - s) * L) := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  · have h1 : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
    rw [intervalIntegral.integral_neg, integral_exp_mul_complex h1]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp
    ring

/-- **The level factor vanishes at the photon:** `1 − e^{(1−s)L} = 0` at `s = 1`.
Proof path: the Ward subtraction deletes the pole at `s = 1` and nothing else at that point. -/
theorem ward_photon (L : ℝ) : 1 - Complex.exp ((1 - (1 : ℂ)) * L) = 0 := by simp

/-- **Spectral positivity:** on photon-free windows the Weil form is an integral of squares at every level. -/
def SpectralPositivity : Prop :=
  ∀ x : ℝ, 1 < x → ∃ μ : Measure ℝ, ∃ F : (ℝ → ℝ) → ℝ → ℂ,
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → weilForm x g = ∫ τ, ‖F g τ‖ ^ 2 ∂μ

/-- **Spectral positivity gives RH** through the sealed `photonFree_iff_rh`.
Proof path: the Källén–Lehmann step closes the photon-free route. -/
theorem rh_of_spectral (h : SpectralPositivity) : RH.Thesis.RiemannHypothesis := by
  refine photonFree_iff_rh.1 fun x hx g hg hM => ?_
  obtain ⟨μ, F, hF⟩ := h x hx
  rw [hF g hg hM]
  exact integral_nonneg fun τ => by positivity

/-- **RH gives spectral positivity**, with `μ = δ₀` and `F g = √(weilForm x g)`: the step is equivalent to RH.
Proof path: shows the spectral form is a restatement unless `F` and `μ` come from elsewhere. -/
theorem spectral_of_rh (h : RH.Thesis.RiemannHypothesis) : SpectralPositivity := by
  intro x hx
  refine ⟨Measure.dirac 0, fun g _ => ((Real.sqrt (weilForm x g) : ℝ) : ℂ), fun g hg hM => ?_⟩
  have h0 : 0 ≤ weilForm x g := photonFree_iff_rh.2 h x hx g hg hM
  rw [integral_dirac]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0]

theorem spectral_iff_rh : SpectralPositivity ↔ RH.Thesis.RiemannHypothesis :=
  ⟨rh_of_spectral, spectral_of_rh⟩

end RH.WardSpectral

#print axioms RH.WardSpectral.ward_identity
#print axioms RH.WardSpectral.ward_photon
#print axioms RH.WardSpectral.rh_of_spectral
#print axioms RH.WardSpectral.spectral_of_rh
#print axioms RH.WardSpectral.spectral_iff_rh
