import RHClose.PSDCertificate
import RHClose.IntMatrixCheck

/-!
# Brick 3, assembled: a positive-semidefiniteness certificate given as integer lists

Every real symmetric `A` with `|A − M/sM| ≤ R/sM` entrywise has a nonnegative quadratic form, provided the integer
lists pass row-wise checks the kernel can run: `WT = (M V)ᵀ`, `C = Vᵀ M V`, the margins `|V|ᵀ R |V|`, a left inverse
`U V = s·I`, and per-row dominance of `C` with margins. `V_{k i} = VT_{i k}/sV`. (`quadForm_nonneg_of_lists`)

Reuse: `PSDCertificate` (dominance, perturbation, congruence), `IntMatrixCheck` (list-to-matrix bridge).
-/

namespace RHClose.ListPSDCertificate

open BigOperators Matrix RHClose.IntMatrixCheck RHClose.PSDCertificate

variable {n : ℕ}

/-- Entry radii propagate through a congruence as `|V|ᵀ R |V|` (any `n`). -/
theorem abs_congr_sub_le (V A M₀ R : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ a b, |A a b - M₀ a b| ≤ R a b) (i j : Fin n) :
    |(Vᵀ * A * V) i j - (Vᵀ * M₀ * V) i j| ≤
      ((Matrix.of fun a b => |V a b|)ᵀ * R * Matrix.of fun a b => |V a b|) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have : V a i * A a b * V b j - V a i * M₀ a b * V b j = V a i * (A a b - M₀ a b) * V b j := by
    ring
  rw [this, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h a b) (abs_nonneg _)) (abs_nonneg _)

/-- **The list certificate.** -/
theorem quadForm_nonneg_of_lists (VT M WT C U R WabsT E : List (List ℤ)) (s : ℤ) (sV sM : ℝ)
    (hsV : 0 < sV) (hsM : 0 < sM) (hs : (s : ℝ) ≠ 0)
    (hVT : Square n VT) (hM : Square n M) (hR : Square n R) (hU : Square n U)
    (hC : Square n C) (hE : Square n E) (hWT : WT.length = n) (hWabsT : WabsT.length = n)
    (hWrow : ∀ j : Fin n, WT.getD j [] = M.map (dot (VT.getD j [])))
    (hCrow : ∀ i : Fin n, C.getD i [] = WT.map (dot (VT.getD i [])))
    (hWabsRow : ∀ j : Fin n, WabsT.getD j [] = R.map (dot ((absRows VT).getD j [])))
    (hErow : ∀ i : Fin n, E.getD i [] = WabsT.map (dot ((absRows VT).getD i [])))
    (hinv : ∀ i j : Fin n, dot (U.getD i []) (VT.getD j []) = if i = j then s else 0)
    (hdom : ∀ i : Fin n, domRow C E i)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = A j i)
    (hencl : ∀ k l, |A k l - (ent M k l : ℝ) / sM| ≤ (ent R k l : ℝ) / sM) (x : Fin n → ℝ) :
    0 ≤ quadForm A x := by
  set Vr : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i => (ent VT i k : ℝ) / sV with hVr
  set M0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => (ent M k l : ℝ) / sM with hM0
  set Rr : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => (ent R k l : ℝ) / sM with hRr
  have hVU := right_inverse_of_check hVT hU s hs sV hsV.ne' hinv
  have hsurj : Function.Surjective (Vr *ᵥ ·) := fun y =>
    ⟨(Matrix.of fun i k : Fin n => (ent U i k : ℝ) * sV / s) *ᵥ y, by
      simp only [Matrix.mulVec_mulVec, hVr, hVU, Matrix.one_mulVec]⟩
  have hs2 : 0 < sV ^ 2 * sM := by positivity
  have hcheck : ∀ i, ∑ j, (|(Vrᵀ * M0 * Vr) i j| +
      ((Matrix.of fun a b => |Vr a b|)ᵀ * Rr * Matrix.of fun a b => |Vr a b|) i j) ≤
      2 * ((Vrᵀ * M0 * Vr) i i -
        ((Matrix.of fun a b => |Vr a b|)ᵀ * Rr * Matrix.of fun a b => |Vr a b|) i i) := by
    intro i
    have hVabs : (Matrix.of fun a b => |Vr a b|) =
        Matrix.of fun k i : Fin n => |(ent VT i k : ℝ) / sV| := by
      ext a b; simp [hVr]
    have hC' : ∀ i j, (Vrᵀ * M0 * Vr) i j = (ent C i j : ℝ) / (sV ^ 2 * sM) := fun i j =>
      real_congr_entry hVT hM hWT hWrow hCrow sV sM hsV.ne' hsM.ne' i j
    have hE' : ∀ i j, ((Matrix.of fun a b => |Vr a b|)ᵀ * Rr * Matrix.of fun a b => |Vr a b|) i j =
        (ent E i j : ℝ) / (sV ^ 2 * sM) := fun i j => by
      rw [hVabs]; exact real_margin_entry hVT hR hWabsT hWabsRow hErow sV sM hsV hsM.ne' i j
    simp only [hC', hE']
    exact real_dominance hC hE _ hs2 hdom i
  have hdd := dominant_of_perturbation (Vrᵀ * A * Vr) (Vrᵀ * M0 * Vr)
    ((Matrix.of fun a b => |Vr a b|)ᵀ * Rr * Matrix.of fun a b => |Vr a b|)
    (abs_congr_sub_le Vr A M0 Rr (fun a b => by simpa [hM0, hRr] using hencl a b)) hcheck
  exact quadForm_nonneg_of_congruence A Vr hA hsurj hdd x

end RHClose.ListPSDCertificate

#print axioms RHClose.ListPSDCertificate.abs_congr_sub_le
#print axioms RHClose.ListPSDCertificate.quadForm_nonneg_of_lists
