import RiemannHypothesis.TheSwing
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

open RiemannHypothesis

/-- The thesis's RH gives our leaf exactly. -/
theorem leaf_of_thesisRH' (h : RiemannHypothesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

/-- **Krein double.** Weil's window form is a difference of squares `‖A g‖² − ‖B g‖²` (a Krein space with fundamental
decomposition `H₊ ⊕ H₋`) whose negative part is a contraction of its positive part: `B = K ∘ A` with `‖K v‖ ≤ ‖v‖`. -/
theorem zeta_ne_zero_of_krein_double
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH' (TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hW x hx g hg]
    have h1 := hK x hx (A x g)
    have h0 : 0 ≤ ‖K x (A x g)‖ := norm_nonneg _
    nlinarith)

/-- **The photon double (Pontryagin Π₁).** One negative direction: `W_x(g) = ‖A g‖² − ⟪u, A g⟫²` with `‖u‖ ≤ 1` — the
photon as the single negative square; positivity is Cauchy–Schwarz. -/
theorem zeta_ne_zero_of_photon_double
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x : ℝ, 1 < x → ‖u x‖ ≤ 1)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - (inner ℝ (u x) (A x g)) ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  leaf_of_thesisRH' (TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hW x hx g hg]
    have hcs : |inner ℝ (u x) (A x g)| ≤ ‖u x‖ * ‖A x g‖ := abs_real_inner_le_norm _ _
    have hn : 0 ≤ ‖A x g‖ := norm_nonneg _
    have hu' := hu x hx
    have hun : 0 ≤ ‖u x‖ := norm_nonneg _
    have h2 : |inner ℝ (u x) (A x g)| ≤ ‖A x g‖ := hcs.trans (by nlinarith)
    have h3 : (inner ℝ (u x) (A x g)) ^ 2 ≤ ‖A x g‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith)

/-- **The golden fold.** The negative (internal, perpendicular-space) part is the positive part contracted by the golden
unit: `‖K v‖ ≤ φ⁻¹ ‖v‖` (cut-and-project: `φ` stretches physical space by `φ`, shrinks internal space by `1/φ`). Then the
form is not only `≥ 0` but `≥ (1 − φ⁻²)‖A g‖² = φ⁻¹‖A g‖²`, a uniform gap. -/
theorem zeta_ne_zero_of_golden_fold
    (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm]
    (A : ℝ → (ℝ → ℝ) → Hp) (K : ℝ → Hp → Hm)
    (hK : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖)
    (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  refine zeta_ne_zero_of_krein_double Hp Hm A K (fun x hx v => ?_) hW
  have h := hK x hx v
  have hφ : Real.goldenRatio⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.one_lt_goldenRatio])
  calc ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖ := h
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ = ‖v‖ := one_mul _

#print axioms zeta_ne_zero_of_krein_double
#print axioms zeta_ne_zero_of_photon_double
#print axioms zeta_ne_zero_of_golden_fold
