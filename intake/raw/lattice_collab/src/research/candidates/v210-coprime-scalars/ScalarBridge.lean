import PhysicalLifts

/-! Scalar bridges for rational coordinates and the actual original octB lattice. -/
namespace DesertOctavian.V210

/-- A real scalar between rational coordinate vectors is rational when the first
vector is nonzero. The second vector may be zero. -/
theorem rational_scalar (x y : VecQ) (a : ℝ) (hx : x ≠ 0)
    (h : castQ y = a • castQ x) :
    ∃ r : ℚ, (r : ℝ) = a ∧ y = r • x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hx (funext hn)
  let r : ℚ := y i / x i
  have hiR : (x i : ℝ) ≠ 0 := by exact_mod_cast hi
  have he : (y i : ℝ) = a * (x i : ℝ) := congrFun h i
  have hr : (r : ℝ) = a := by
    dsimp [r]
    push_cast
    exact (div_eq_iff hiR).mpr he
  refine ⟨r, hr, ?_⟩
  funext j
  change y j = r * x j
  have hj : (y j : ℝ) = (r : ℝ) * (x j : ℝ) := by
    rw [hr]
    exact congrFun h j
  exact_mod_cast hj

/-- Physical k/12 proportionality scales the original integer octB coefficients.
Triangular back substitution uses the literal original basis, with no prime
exclusions or nonzero-vector hypothesis. -/
theorem physical_lattice_proportional_coefficients (c d : VecZ) (a : ℝ)
    (h : physicalVec (latticeVec d) = a • physicalVec (latticeVec c)) :
    ∀ k, (d k : ℝ) = a * (c k : ℝ) := by
  have hraw (k : Fin 8) : (latticeVec d k : ℝ) = a * (latticeVec c k : ℝ) := by
    have hk := congrFun h k
    change (1 / 12 : ℝ) * (latticeVec d k : ℝ) =
      a * ((1 / 12 : ℝ) * (latticeVec c k : ℝ)) at hk
    linarith
  have h0 := hraw 0
  have h1 := hraw 1
  have h2 := hraw 2
  have h3 := hraw 3
  have h4 := hraw 4
  have h5 := hraw 5
  have h6 := hraw 6
  have h7 := hraw 7
  simp only [latticeVec_apply, Generations.octB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  have hc0 : (d 0 : ℝ) = a * (c 0 : ℝ) := by nlinarith only [h0]
  have hc1 : (d 1 : ℝ) = a * (c 1 : ℝ) := by nlinarith only [h1]
  have hc2 : (d 2 : ℝ) = a * (c 2 : ℝ) := by nlinarith only [h2]
  have hc3 : (d 3 : ℝ) = a * (c 3 : ℝ) := by nlinarith only [h3, hc1, hc2]
  have hc4 : (d 4 : ℝ) = a * (c 4 : ℝ) := by nlinarith only [h4, hc2]
  have hc5 : (d 5 : ℝ) = a * (c 5 : ℝ) := by nlinarith only [h5, hc1, hc3]
  have hc6 : (d 6 : ℝ) = a * (c 6 : ℝ) := by nlinarith only [h6, hc0, hc2, hc3]
  have hc7 : (d 7 : ℝ) = a * (c 7 : ℝ) := by
    nlinarith only [h7, hc1, hc2, hc3, hc5]
  intro k
  fin_cases k <;> assumption

end DesertOctavian.V210
