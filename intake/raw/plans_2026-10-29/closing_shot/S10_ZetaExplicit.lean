namespace RH.Shot

/-- **ζ's entire completion** `ξ(s) = s(s − 1)Λ₀(s) + 1` (`= s(s − 1)Λ(s)` away from `0, 1`). -/
noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

lemma xi_zero : xi 0 = 1 := by simp [xi]

/-- **ζ's explicit formula, zero side, from the sealed argument principle.** For any rectangle whose boundary avoids
the zeros of `ξ` and any `h` holomorphic on it, `(2πi)⁻¹ ∮ h · ξ'/ξ = Σ_{ρ ∈ rect} ord_ρ(ξ) · h(ρ)`. -/
theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset,
        (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ hre him hbd hh

/-- The zeros of `ξ` with `0 < Re s < 1`... are the zeros of `ζ` there: `ξ s = s(s−1)Λ(s)` and `Λ = Γℝ · ζ`. -/
lemma xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) : xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

end RH.Shot
