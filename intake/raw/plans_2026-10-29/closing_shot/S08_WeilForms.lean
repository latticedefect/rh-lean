noncomputable def pairing {n : ℕ} (σ : Fin n → Fin n) (a : Fin n → ℂ) : ℂ :=
  ∑ j, a j * conj (a (σ j))

/-- **Weil's criterion, finite core.** If `σ` is an involution pairing `γ_j` with `conj γ_j`, and the pairing form has
nonnegative real part for every coefficient vector, then every `γ_j` is real (every zero `½ + iγ_j` is on the line). -/
theorem real_of_pairing_nonneg {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (hpos : ∀ a : Fin n → ℂ, 0 ≤ (pairing σ a).re) (j : Fin n) : (γ j).im = 0 := by
  by_contra hne
  have hσj : σ j ≠ j := by
    intro h; apply hne
    have := hσ j; rw [h] at this
    have := congrArg Complex.im this; simp at this; linarith
  set a : Fin n → ℂ := fun k => if k = j then 1 else if k = σ j then -1 else 0 with ha
  have hval : pairing σ a = -2 := by
    unfold pairing
    rw [Fintype.sum_eq_add j (σ j) (Ne.symm hσj) (fun k hk => by simp [ha, hk.1, hk.2])]
    simp [ha, hinv, hσj, Ne.symm hσj]
    norm_num
  have := hpos a; rw [hval] at this; norm_num at this

/-- **Positivity transport for forms.** A limit of positive forms is positive. -/
theorem pairing_pos_of_limit {n : ℕ} (σ : Fin n → Fin n) (Q : ℕ → (Fin n → ℂ) → ℝ)
    (hQpos : ∀ k a, 0 ≤ Q k a) (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds (pairing σ a).re))
    (a : Fin n → ℂ) : 0 ≤ (pairing σ a).re :=
  ge_of_tendsto (hconv a) (Filter.Eventually.of_forall fun k => hQpos k a)

/-- **Route 1 with forms, finite model.** If positive level forms converge to the zero-pairing form, every zero is on
the line. -/
theorem on_line_of_level_forms {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (Q : ℕ → (Fin n → ℂ) → ℝ) (hQpos : ∀ k a, 0 ≤ Q k a)
    (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds (pairing σ a).re)) (j : Fin n) :
    (γ j).im = 0 :=
  real_of_pairing_nonneg γ σ hσ hinv (pairing_pos_of_limit σ Q hQpos hconv) j

end RH.Shot
