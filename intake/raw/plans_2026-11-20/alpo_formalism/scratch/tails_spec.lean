import TailsLandau
open RH.TailsLandau RH.GzDoor DirichletCharacter
-- the specification's statements, restated on our objects, and closed by the theorems of TailsLandau
example : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ n).im = 0) →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ θ ≤ Gz x - Gchi χ x) →
  (∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) ∧
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s = analyticOrderAt (DirichletCharacter.LFunction χ) s := by
  intro N _ χ hχ hre θ hθ _ hb
  obtain ⟨h1, h2⟩ := oc_step χ hχ hre hθ hb
  exact ⟨fun σ h _ => h1 σ h, h2⟩
example : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → (∀ n : ℕ, (χ n).im = 0) →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → Gz x - Gchi χ x ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s = analyticOrderAt (DirichletCharacter.LFunction χ) s :=
  fun N _ χ hχ hre θ hθ _ hr hb => oc_step_upper χ hχ hre hθ hr hb
example : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (w : ι → ℝ),
  (∀ i, χ i ≠ 1) → (∀ i (n : ℕ), (χ i n).im = 0) → (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ θ ≤ ∑ i, w i * (Gz x - Gchi (χ i) x)) →
  (∀ i, 0 < w i → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) ∧
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s ≠ ⊤ ∧
    (∀ i, analyticOrderAt (DirichletCharacter.LFunction (χ i)) s ≠ ⊤) ∧
    (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ) =
      ∑ i, w i * (analyticOrderNatAt (DirichletCharacter.LFunction (χ i)) s : ℝ) := by
  intro ι _ N _ χ w hχ hre hw _ θ hθ _ hb
  obtain ⟨h1, h2⟩ := oc_avg χ w hχ hre hw hθ hb
  exact ⟨fun i hi σ h _ => h1 i hi σ h, h2⟩
example : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (w : ι → ℝ),
  (∀ i, χ i ≠ 1) → (∀ i (n : ℕ), (χ i n).im = 0) → (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
  ∀ θ : ℝ, 0 < θ → θ < 1 →
  (∀ i, 0 < w i → ∀ σ : ℝ, θ < σ → σ < 1 → DirichletCharacter.LFunction (χ i) σ ≠ 0) →
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∑ i, w i * (Gz x - Gchi (χ i) x) ≤ C * x ^ θ) →
  ∀ s : ℂ, θ < s.re → s ≠ 1 →
    analyticOrderAt riemannZeta s ≠ ⊤ ∧
    (∀ i, analyticOrderAt (DirichletCharacter.LFunction (χ i)) s ≠ ⊤) ∧
    (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ) =
      ∑ i, w i * (analyticOrderNatAt (DirichletCharacter.LFunction (χ i)) s : ℝ) :=
  fun ι _ N _ χ w hχ hre hw _ θ hθ _ hr hb => oc_avg_upper χ w hχ hre hw hθ hr hb
example : ∀ (ι : Type) (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : (i : ι) → DirichletCharacter ℂ (N i)),
  (∀ i, χ i ≠ 1) → (∀ i (n : ℕ), (χ i n).im = 0) →
  (∀ i, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi (χ i) x) →
  (∀ s : ℂ, 1 / 2 < s.re → ∃ i, DirichletCharacter.LFunction (χ i) s ≠ 0) →
  RiemannHypothesis :=
  fun ι N _ χ hχ hre hb hc => riemannHypothesis_of_tails_lower χ hχ hre hb hc
