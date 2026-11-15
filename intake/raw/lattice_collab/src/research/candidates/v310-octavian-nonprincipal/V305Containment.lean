import V305Native

/-!
V310 containment obstruction: no native `x` of norm `1203` has `L x ≤ L c`.
Every containment column `x * v ∈ L c` supplies its own integral preimage; the preimage
difference has norm divisible by `401` and at most `12 * N(v)`, hence vanishes when
`12 * N(v) < 401`. The two literal probes `t1`, `t2` (norms `2`, `3`) are such columns.
Structural fact only.
-/
noncomputable section
namespace DesertOctavian.V305Nonprincipal
open DesertOctavian

/-- Denominator-cleared preimage difference: `c * (w - u * v) = (j * u) * v - j * (u * v)`
in physical coordinates, with exactly these parentheses. -/
theorem preimage_difference (u v w x : VecZ) (hu : latticeProduct c u = x)
    (hw : latticeProduct c w = latticeProduct x v) :
    star (phys c) (phys w - star (phys u) (phys v)) =
      star (star E4 (phys u)) (phys v) - star E4 (star (phys u) (phys v)) := by
  have h1 : star (phys c) (phys w) = star (star (phys c) (phys u)) (phys v) := by
    rw [phys_mul, phys_mul, hu, phys_mul, hw]
  rw [star_sub_right, h1, phys_c, star_Cr, star_Cr, star_add_left, star_smul_left]
  abel

/-- A containment column of small norm has vanishing associator. -/
theorem associator_vanishes (u v w x : VecZ) (hu : latticeProduct c u = x)
    (hNu : latticeN u = 3) (hw : latticeProduct c w = latticeProduct x v)
    (hv : 12 * latticeN v < 401) :
    star (star E4 (phys u)) (phys v) - star E4 (star (phys u) (phys v)) = 0 := by
  have hpre := preimage_difference u v w x hu hw
  have hdiff : phys w - star (phys u) (phys v) = phys (w - latticeProduct u v) := by
    rw [phys_sub, phys_mul]
  have hn : normSq (phys w - star (phys u) (phys v)) =
      ((latticeN (w - latticeProduct u v) : ℤ) : ℝ) := by
    rw [hdiff]
    exact latticeN_eval _
  have hNc : normSq (phys c) = 401 := by
    have h := latticeN_eval c
    rw [latticeN_c] at h
    rw [h]
    norm_num
  have hNU : normSq (phys u) = 3 := by
    have h := latticeN_eval u
    rw [hNu] at h
    rw [h]
    norm_num
  have hNV : normSq (phys v) = ((latticeN v : ℤ) : ℝ) := latticeN_eval v
  have hle : normSq (star (star E4 (phys u)) (phys v) - star E4 (star (phys u) (phys v))) ≤
      12 * ((latticeN v : ℤ) : ℝ) := by
    have h := normSq_sub_le (star (star E4 (phys u)) (phys v)) (star E4 (star (phys u) (phys v)))
    rw [normSq_star, normSq_star, normSq_star, normSq_star, normSq_E4, hNU, hNV] at h
    linarith
  have heq : normSq (star (star E4 (phys u)) (phys v) - star E4 (star (phys u) (phys v))) =
      401 * ((latticeN (w - latticeProduct u v) : ℤ) : ℝ) := by
    rw [← hpre, normSq_star, hNc, hn]
  have hint : 401 * latticeN (w - latticeProduct u v) ≤ 12 * latticeN v := by
    have h : (401 : ℝ) * ((latticeN (w - latticeProduct u v) : ℤ) : ℝ) ≤
        12 * ((latticeN v : ℤ) : ℝ) := by
      rw [← heq]
      exact hle
    exact_mod_cast h
  have hnn := latticeN_nonneg (w - latticeProduct u v)
  have hz : latticeN (w - latticeProduct u v) = 0 := by omega
  rw [← normSq_eq_zero_iff, heq, hz]
  norm_num

theorem latticeVec_eq_zero_of_phys (a : VecZ) (s : Fin 8) (h : phys a s = 0) :
    latticeVec a s = 0 := by
  have h' : (1 / 12 : ℝ) * ((latticeVec a s : ℤ) : ℝ) = 0 := h
  have h2 : ((latticeVec a s : ℤ) : ℝ) = 0 := by linarith
  exact_mod_cast h2

theorem sq_add_sq_ne_three (A B : ℤ) : A ^ 2 + B ^ 2 ≠ 3 := by
  intro h
  have hA1 : -1 ≤ A := by nlinarith [sq_nonneg (A + 2), sq_nonneg B]
  have hA2 : A ≤ 1 := by nlinarith [sq_nonneg (A - 2), sq_nonneg B]
  have hB1 : -1 ≤ B := by nlinarith [sq_nonneg (B + 2), sq_nonneg A]
  have hB2 : B ≤ 1 := by nlinarith [sq_nonneg (B - 2), sq_nonneg A]
  interval_cases A <;> interval_cases B <;> norm_num at h

/-- A native element whose associators with both literal probes vanish has norm `≠ 3`. -/
theorem norm_ne_three_of_assoc (u : VecZ)
    (h1 : star (star E4 (phys u)) E1 - star E4 (star (phys u) E1) = 0)
    (h2 : star (star E4 (phys u)) E2 - star E4 (star (phys u) E2) = 0) :
    latticeN u ≠ 3 := by
  rw [assoc_E4_E1] at h1
  rw [assoc_E4_E2] at h2
  have e2 := congrFun h1 2
  have e3 := congrFun h1 3
  have e6 := congrFun h1 6
  have e7 := congrFun h1 7
  have f3 := congrFun h2 3
  have f7 := congrFun h2 7
  simp only [Matrix.cons_val, Pi.zero_apply] at e2 e3 e6 e7 f3 f7
  have p1 : phys u 1 = 0 := by linarith
  have p2 : phys u 2 = 0 := by linarith
  have p3 : phys u 3 = 0 := by linarith
  have p5 : phys u 5 = 0 := by linarith
  have p6 : phys u 6 = 0 := by linarith
  have p7 : phys u 7 = 0 := by linarith
  have k1 := latticeVec_eq_zero_of_phys u 1 p1
  have k2 := latticeVec_eq_zero_of_phys u 2 p2
  have k3 := latticeVec_eq_zero_of_phys u 3 p3
  have k5 := latticeVec_eq_zero_of_phys u 5 p5
  have k6 := latticeVec_eq_zero_of_phys u 6 p6
  have k7 := latticeVec_eq_zero_of_phys u 7 p7
  simp only [latticeVec_coords, Matrix.cons_val_one, Matrix.cons_val] at k1 k2 k3 k5 k6 k7
  have u1 : u 1 = 0 := by omega
  have u2 : u 2 = 0 := by omega
  have u3 : u 3 = 0 := by omega
  have u5 : u 5 = 0 := by omega
  have u7 : u 7 = 0 := by omega
  have u0 : u 0 = -2 * u 6 := by omega
  have hN : latticeN u = u 6 ^ 2 + u 4 ^ 2 := by
    simp only [latticeN]
    rw [u1, u2, u3, u5, u7, u0]
    ring
  rw [hN]
  exact sq_add_sq_ne_three _ _

/-- No native element of norm `1203` generates a left image inside `L c`. -/
theorem no_left_containment (x : VecZ) (hx : latticeN x = 1203) : ¬ L x ≤ L c := by
  intro hle
  obtain ⟨u, hu⟩ := mem_L.1 (hle (self_mem_L x))
  have hNu : latticeN u = 3 := by
    have h := latticeN_mul c u
    rw [hu, hx, latticeN_c] at h
    omega
  have hD : ∀ v : VecZ, 12 * latticeN v < 401 →
      star (star E4 (phys u)) (phys v) - star E4 (star (phys u) (phys v)) = 0 := by
    intro v hv
    obtain ⟨w, hw⟩ := mem_L.1 (hle (mem_L.2 ⟨v, rfl⟩))
    exact associator_vanishes u v w x hu hNu hw hv
  have h1 := hD t1 (by rw [latticeN_t1]; norm_num)
  have h2 := hD t2 (by rw [latticeN_t2]; norm_num)
  rw [phys_t1] at h1
  rw [phys_t2] at h2
  exact norm_ne_three_of_assoc u h1 h2 hNu

end DesertOctavian.V305Nonprincipal
