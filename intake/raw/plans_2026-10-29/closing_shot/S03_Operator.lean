open scoped InnerProductSpace

/-- An eigenvalue of a self-adjoint operator is real. -/
theorem eigenvalue_im_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) {μ : ℂ} {v : E} (hv : v ≠ 0) (hAv : A v = μ • v) :
    μ.im = 0 := by
  have hsym : (A : E →ₗ[ℂ] E).IsSymmetric := hA.isSymmetric
  have hev : Module.End.HasEigenvalue (A : E →ₗ[ℂ] E) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩
  have := hsym.conj_eigenvalue_eq_self hev
  exact Complex.conj_eq_iff_im.mp this

/-- **Hilbert–Pólya, with an operator.** If some self-adjoint operator `A` has, for every zero `ρ` of `ζ` right of the
line, an eigenvector with eigenvalue `ρ(1 − ρ)`, then `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_hilbertPolya {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_selfAdjoint (fun s hz hs' => by
    obtain ⟨v, hv, hAv⟩ := hspec s hz hs'
    exact eigenvalue_im_eq_zero A hA hv hAv) s hs

/-- **The same, on the repository's Brandt tower.** If every zero of `ζ` right of the line is realised as an
eigenvalue `ρ(1 − ρ)` of some level's self-adjoint operator `Tw.A k` (`RH.HilbertPolya.Tower`), then
`ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem zeta_ne_zero_of_tower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Tw : RH.HilbertPolya.Tower E)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re →
      ∃ k : ℕ, ∃ v : E, v ≠ 0 ∧ Tw.A k v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_selfAdjoint (fun s hz hs' => by
    obtain ⟨k, v, hv, hAv⟩ := hspec s hz hs'
    exact eigenvalue_im_eq_zero (Tw.A k) (Tw.selfAdjoint k) hv hAv) s hs

end RH.Shot

#print axioms RH.Shot.eigenvalue_im_eq_zero
#print axioms RH.Shot.zeta_ne_zero_of_hilbertPolya
#print axioms RH.Shot.zeta_ne_zero_of_tower
