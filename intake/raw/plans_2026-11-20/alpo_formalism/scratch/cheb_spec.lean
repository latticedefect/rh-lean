import FamilyW3
open RH.GzDoor RH.GzBar RH.GzCheb RH.FamilyW3 RH.FamilyDoor
-- the specification's statements (alpo tree, ZetaNonvanishingChebyshevWeights.lean and StatementFL.lean), restated
-- on our objects and closed by the theorems of ChebyshevAverage and FamilyW3
example : ∃ K : ℝ, ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
    |chebAverage m x Gz - Gcheb x| ≤ K * x * (1 + Real.log m) / m := cheb_weight_approx
example : ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 < θ → θ < 1 →
    (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ θ) →
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := zetaLandauCheb
example : ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
    (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ (θ + ε)) →
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := zetaLandauChebEps
example : ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
    (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebAverage m x Gz ≤ C * x ^ (θ + ε)) →
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := zeta_ne_zero_of_chebAverage
example : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ),
    (∀ i, χ i ≠ 1) →
    (∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) →
    ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 < θ → θ < 1 →
    (∀ i, c i ≠ 0 → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) →
    (∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * famComb N χ c x ≤ C * x ^ θ) →
    ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 →
      (∀ i, c i ≠ 0 → DirichletCharacter.LFunction (χ i) ρ ≠ 0) → riemannZeta ρ ≠ 0 := by
  intro ι _ N _ χ c hχ hIm s₀ hs₀ θ hθ0 hθ1 hL hb
  classical
  exact family_landau_c hχ hIm s₀ hs₀ θ hθ0 hθ1 hL hb
example : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (c : ι → ℂ),
    (∀ i, χ i ≠ 1) →
    (∀ x : ℝ, 1 ≤ x → (∑ i, c i * gChi (χ i) x).im = 0) →
    ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
    (∀ i, c i ≠ 0 → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebAverage m x (famComb N χ c) ≤ C * x ^ (θ + ε)) →
    ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 →
      (∀ i, c i ≠ 0 → DirichletCharacter.LFunction (χ i) ρ ≠ 0) → riemannZeta ρ ≠ 0 := by
  intro ι _ N _ χ c hχ hIm s₀ hs₀ θ hθ0 hθ1 hL hb
  classical
  exact family_landau_c_w3 hχ hIm s₀ hs₀ θ hθ0 hθ1 hL hb
-- gChi is their GchiC: SchiC χ x + (L'(1,χ)/L(1,χ)) * x
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) :
    gChi χ x = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * ((x / n - 1 : ℝ) : ℂ))
      + (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1) * x := by
  unfold gChi RH.FamilyDoor.Schi; ring
