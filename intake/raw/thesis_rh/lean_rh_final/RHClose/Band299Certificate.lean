import RHClose.PSDCertificate
import RHClose.verification.September21Band299Weld

/-!
# Brick 2: `hML` from a numerical certificate

`hML` (the `(1, 2.99]` band's 45×45 Legendre pencil) is exactly nonnegativity of the quadratic form of
`pencil = crossForm(legLp i, legLp l) − lam·W`, `W = diag(2a/(4i+1))` (`hML_of_quadForm_nonneg`). A certificate is:
a centre `M₀` and radii `R` enclosing `pencil` entrywise, a matrix `V` with a right inverse `U`, and the dominance
check on `Vᵀ M₀ V` with margins `|V|ᵀ R |V|`. `hML_of_certificate` turns it into `hML`, and
`stability_band_299_of_certificate` into Weil positivity on `(1, 2.99]`.

This file proves the implication only. It supplies no enclosure (brick 4) and runs no check (brick 3).
Reuse: `RHClose.PSDCertificate`, `MatrixBlock.crossForm_comm`, `Band299Weld.stability_band_299_of_legendre`.
-/

namespace RHClose.Band299Certificate

open RiemannHypothesis RiemannHypothesis.BandKernel RiemannHypothesis.WindowL2
open RiemannHypothesis.MatrixBlock RHClose.LegendreBlock RHClose.PSDCertificate Matrix

noncomputable section

/-- The pencil matrix of `hML`. -/
def pencil : Matrix (Fin J₀) (Fin J₀) ℝ := fun i l =>
  crossForm x₀ T₀ (halfWidth x₀) (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ)) -
    if i = l then lam * (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)) else 0

theorem pencil_symm (i l : Fin J₀) : pencil i l = pencil l i := by
  unfold pencil
  rw [crossForm_comm]
  by_cases h : i = l
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- `hML` is nonnegativity of the pencil's quadratic form. -/
theorem hML_of_quadForm_nonneg (h : ∀ d, 0 ≤ PSDCertificate.quadForm pencil d) (d : Fin J₀ → ℝ) :
    lam * (∑ i : Fin J₀, d i ^ 2 * (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)))
      ≤ ∑ i : Fin J₀, ∑ l : Fin J₀,
          d i * d l * crossForm x₀ T₀ (halfWidth x₀)
            (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ)) := by
  have hq := h d
  have hexp : PSDCertificate.quadForm pencil d = (∑ i : Fin J₀, ∑ l : Fin J₀,
      d i * d l * crossForm x₀ T₀ (halfWidth x₀)
        (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ))) -
      lam * (∑ i : Fin J₀, d i ^ 2 * (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1))) := by
    unfold PSDCertificate.quadForm pencil
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      ring
  linarith

/-- The entrywise absolute value of a matrix. -/
def absMat (V : Matrix (Fin J₀) (Fin J₀) ℝ) : Matrix (Fin J₀) (Fin J₀) ℝ := fun a b => |V a b|

theorem congr_apply (V A : Matrix (Fin J₀) (Fin J₀) ℝ) (i j : Fin J₀) :
    (Vᵀ * A * V) i j = ∑ b, ∑ a, V a i * A a b * V b j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-- Entry errors propagate through the congruence as `|V|ᵀ R |V|`. -/
theorem abs_congr_sub_le (V A M₀ R : Matrix (Fin J₀) (Fin J₀) ℝ)
    (h : ∀ a b, |A a b - M₀ a b| ≤ R a b) (i j : Fin J₀) :
    |(Vᵀ * A * V) i j - (Vᵀ * M₀ * V) i j| ≤ ((absMat V)ᵀ * R * absMat V) i j := by
  rw [congr_apply, congr_apply, congr_apply, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have : V a i * A a b * V b j - V a i * M₀ a b * V b j = V a i * (A a b - M₀ a b) * V b j := by ring
  rw [this, abs_mul, abs_mul]
  unfold absMat
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h a b) (abs_nonneg _)) (abs_nonneg _)

/-- A right inverse makes `V` surjective as a map on vectors. -/
theorem surjective_of_right_inverse (V U : Matrix (Fin J₀) (Fin J₀) ℝ) (hVU : V * U = 1) :
    Function.Surjective (V *ᵥ ·) := fun x => ⟨U *ᵥ x, by
  simp only [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]⟩

/-- **`hML` from a certificate.** -/
theorem hML_of_certificate (M₀ R V U : Matrix (Fin J₀) (Fin J₀) ℝ) (hVU : V * U = 1)
    (hencl : ∀ i l, |pencil i l - M₀ i l| ≤ R i l)
    (hcheck : ∀ i, ∑ j, (|(Vᵀ * M₀ * V) i j| + ((absMat V)ᵀ * R * absMat V) i j) ≤
      2 * ((Vᵀ * M₀ * V) i i - ((absMat V)ᵀ * R * absMat V) i i))
    (d : Fin J₀ → ℝ) :
    lam * (∑ i : Fin J₀, d i ^ 2 * (2 * halfWidth x₀ / (4 * ((i : ℕ) : ℝ) + 1)))
      ≤ ∑ i : Fin J₀, ∑ l : Fin J₀,
          d i * d l * crossForm x₀ T₀ (halfWidth x₀)
            (legLp (halfWidth x₀) (i : ℕ)) (legLp (halfWidth x₀) (l : ℕ)) := by
  refine hML_of_quadForm_nonneg (fun x => ?_) d
  have hdd := dominant_of_perturbation (Vᵀ * pencil * V) (Vᵀ * M₀ * V)
    ((absMat V)ᵀ * R * absMat V) (abs_congr_sub_le V pencil M₀ R hencl) hcheck
  exact quadForm_nonneg_of_congruence pencil V pencil_symm
    (surjective_of_right_inverse V U hVU) hdd x

/-- **Weil positivity on `(1, 2.99]` from a certificate.** -/
theorem stability_band_299_of_certificate (M₀ R V U : Matrix (Fin J₀) (Fin J₀) ℝ)
    (hVU : V * U = 1) (hencl : ∀ i l, |pencil i l - M₀ i l| ≤ R i l)
    (hcheck : ∀ i, ∑ j, (|(Vᵀ * M₀ * V) i j| + ((absMat V)ᵀ * R * absMat V) i j) ≤
      2 * ((Vᵀ * M₀ * V) i i - ((absMat V)ᵀ * R * absMat V) i i)) :
    ∀ y : ℝ, 1 < y → y ≤ x₀ → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  RHClose.Verification.Band299Weld.stability_band_299_of_legendre
    (hML_of_certificate M₀ R V U hVU hencl hcheck)

end
end RHClose.Band299Certificate

#print axioms RHClose.Band299Certificate.pencil_symm
#print axioms RHClose.Band299Certificate.hML_of_quadForm_nonneg
#print axioms RHClose.Band299Certificate.abs_congr_sub_le
#print axioms RHClose.Band299Certificate.hML_of_certificate
#print axioms RHClose.Band299Certificate.stability_band_299_of_certificate
