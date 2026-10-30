theorem re_eq_half_of_eigen_of_ge_quarter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (ρ : ℂ) {v : E} (hv : v ≠ 0) (hAv : A v = (ρ * (1 - ρ)) • v) : ρ.re = 1 / 2 := by
  have him := eigenvalue_im_eq_zero A hA hv hAv
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have hinner : (⟪v, A v⟫_ℂ).re = (ρ * (1 - ρ)).re * ‖v‖ ^ 2 := by
    rw [hAv, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, him]
    left; norm_cast
  have hge : 1 / 4 ≤ (ρ * (1 - ρ)).re := by
    have := hpos v; rw [hinner] at this; nlinarith
  have hre : (ρ * (1 - ρ)).re = ρ.re * (1 - ρ.re) + ρ.im ^ 2 := by
    simp [Complex.mul_re]; ring
  have himf : (ρ * (1 - ρ)).im = ρ.im * (1 - 2 * ρ.re) := by
    simp [Complex.mul_im]; ring
  rw [himf] at him
  rcases mul_eq_zero.mp him with h | h
  · rw [hre, h] at hge
    nlinarith [sq_nonneg (ρ.re - 1 / 2)]
  · linarith

/-- **HSP closes the leaf.** If every zero of `ζ` right of the line is realised as an eigenvalue `ρ(1 − ρ)` of one
self-adjoint operator `A ≥ 1/4`, then `riemannZeta s ≠ 0` for `Re s > 1/2`. No ζ-specific lemma is used: the
operator's positivity excludes the exceptional (real) zeros. -/
theorem zeta_ne_zero_of_HSP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ v : E, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hAv⟩ := hspec s hz hs
  have := re_eq_half_of_eigen_of_ge_quarter A hA hpos s hv hAv
  linarith

end RH.Shot
