import CompositeMetric

/-! Arithmetic separation for the literal normalized return-after-outer profile.
The raw input is unnormalized, so its oriented cross-gradient has one common
profile denominator. All definitions precede and are independent of rigidity. -/
noncomputable section
namespace DesertOctavian.V183
open MvPolynomial

/-- The original integral ordered composition, with both occurrences of b. -/
def rawCompositeMap {R : Type*} [CommRing R] (b i j v : Fin 8 → R) : Fin 8 → R :=
  star j (star i (V134.outer b v))

/-- Independent integral input polynomial. -/
def rawInputPolynomial : ClockPolyZ := fieldNormPoly (fun r => X r)

/-- Independent integral profile of the literal raw ordered composition. -/
def rawCompositePolynomial (b i j : VecZ) : ClockPolyZ :=
  fieldNormPoly (rawCompositeMap (fun r => C (b r))
    (fun r => C (i r)) (fun r => C (j r)) (fun r => X r))

/-- Orientation agrees with V181: P*dQ-Q*dP. -/
def rawCompositeCrossGradient (b i j : VecZ) (r : Fin 8) : ClockPolyZ :=
  rawCompositePolynomial b i j * pderiv r rawInputPolynomial -
    rawInputPolynomial * pderiv r (rawCompositePolynomial b i j)

/-- The exact vector clearing denominator derived below from physical k/12. -/
def compositeVectorDenominator (m n : ℕ) : ℝ := 12^4 * (m : ℝ) * (n : ℝ)

/-- Degree-eight field norm of the actual composite has this denominator. -/
def compositeDenominator (m n : ℕ) : ℝ := compositeVectorDenominator m n ^ 8

theorem octConj_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : Fin 8 → R) :
    octConj (fun r => f (b r)) = fun r => f (octConj b r) := by
  funext r
  fin_cases r <;> simp [octConj]

theorem h_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (fun r => f (V134.h r : R)) = (V134.h : Fin 8 → S) := by
  funext r
  fin_cases r <;> simp [V134.h]

theorem rawCompositeMap_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b i j v : Fin 8 → R) :
    rawCompositeMap (fun r => f (b r)) (fun r => f (i r))
      (fun r => f (j r)) (fun r => f (v r)) =
      fun r => f (rawCompositeMap b i j v r) := by
  simp only [rawCompositeMap, V134.outer, octConj_map, ← h_map f, star_map]

theorem rawInputPolynomial_eval (v : VecR) :
    eval₂ (Int.castRingHom ℝ) v rawInputPolynomial = fieldNormPoly v := by
  have h := fieldNormPoly_map (eval₂Hom (Int.castRingHom ℝ) v)
    (fun r => (X r : ClockPolyZ))
  simpa only [rawInputPolynomial, eval₂Hom_X'] using h.symm

theorem rawCompositePolynomial_eval (b i j : VecZ) (v : VecR) :
    eval₂ (Int.castRingHom ℝ) v (rawCompositePolynomial b i j) =
      fieldNormPoly (rawCompositeMap (castZ b) (castZ i) (castZ j) v) := by
  let f := eval₂Hom (Int.castRingHom ℝ) v
  have h := rawCompositeMap_map f (fun r => C (b r))
    (fun r => C (i r)) (fun r => C (j r)) (fun r => X r)
  have hn := fieldNormPoly_map f (rawCompositeMap (fun r => C (b r))
    (fun r => C (i r)) (fun r => C (j r)) (fun r => X r))
  simpa only [rawCompositePolynomial, castZ, f, eval₂Hom_C, eval₂Hom_X'] using
    hn.symm.trans (congrArg fieldNormPoly h.symm)

theorem inputPolynomial_integer_form :
    V180.inputPolynomial = map (Int.castRingHom ℝ) rawInputPolynomial := by
  apply MvPolynomial.funext
  intro v
  rw [V180.inputPolynomial_eval, eval_map, rawInputPolynomial_eval]

theorem octConj_smul {R : Type*} [CommRing R] (a : R) (b : Fin 8 → R) :
    octConj (a • b) = a • octConj b := by
  simpa only [zero_smul, add_zero] using V134.octConj_combination b b a 0

/-- All four physical index factors survive, in the original multiplication order. -/
theorem collisionLinear_physical_integer_form {m n : ℕ}
    (b : ShellIndex m) (i j : ShellIndex n) (v : VecR) :
    V151.collisionLinear (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) v =
      (compositeVectorDenominator m n)⁻¹ •
        rawCompositeMap (castZ b.1) (castZ i.1) (castZ j.1) v := by
  rw [V151.collisionLinear_apply, V151.normalizedOuterLinear_apply,
    physicalVec_norm_shell i.2, physicalVec_norm_shell b.2]
  simp only [physicalVec, V134.outer, octConj_smul, star_smul_left,
    star_smul_right, smul_smul, rawCompositeMap]
  congr 1
  simp only [compositeVectorDenominator, mul_inv_rev]
  ring

theorem compositeVectorDenominator_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < compositeVectorDenominator m n := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold compositeVectorDenominator
  positivity

theorem compositeDenominator_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < compositeDenominator m n := pow_pos (compositeVectorDenominator_pos hm hn) 8

/-- Exact normalization for every actual shell index; positivity is needed only
for the later positive coefficient bound, not for this algebraic identity. -/
theorem compositePolynomial_integer_form {m n : ℕ}
    (b : ShellIndex m) (i j : ShellIndex n) :
    V180.compositePolynomial (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) =
      C ((compositeDenominator m n)⁻¹) *
        map (Int.castRingHom ℝ) (rawCompositePolynomial b.1 i.1 j.1) := by
  apply MvPolynomial.funext
  intro v
  rw [V180.compositePolynomial_eval, V179.physicalCompositeProfile,
    collisionLinear_physical_integer_form, fieldNormPoly_smul]
  simp only [eval_mul, eval_C, eval_map, rawCompositePolynomial_eval,
    compositeDenominator, inv_pow]

/-- The integral map is carried to the literal real map by the integer cast. -/
theorem rawCompositeMap_castZ (b i j v : VecZ) :
    rawCompositeMap (castZ b) (castZ i) (castZ j) (castZ v) =
      castZ (rawCompositeMap b i j v) :=
  rawCompositeMap_map (Int.castRingHom ℝ) b i j v

theorem rawInputPolynomial_eval_int (v : VecZ) :
    eval v rawInputPolynomial = fieldNormPoly v := by
  have h := fieldNormPoly_map (eval v) (fun r => (X r : ClockPolyZ))
  simpa only [rawInputPolynomial, eval_X] using h.symm

theorem rawCompositePolynomial_eval_int (b i j v : VecZ) :
    eval v (rawCompositePolynomial b i j) = fieldNormPoly (rawCompositeMap b i j v) := by
  let f := eval v
  have h := rawCompositeMap_map f (fun r => C (b r))
    (fun r => C (i r)) (fun r => C (j r)) (fun r => X r)
  have hn := fieldNormPoly_map f (rawCompositeMap (fun r => C (b r))
    (fun r => C (i r)) (fun r => C (j r)) (fun r => X r))
  simpa only [rawCompositePolynomial, f, eval_C, eval_X] using
    hn.symm.trans (congrArg fieldNormPoly h.symm)

theorem compositePolynomial_coeff {m n : ℕ}
    (b : ShellIndex m) (i j : ShellIndex n) (d : Fin 8 →₀ ℕ) :
    coeff d (V180.compositePolynomial (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) =
      ((coeff d (rawCompositePolynomial b.1 i.1 j.1) : ℤ) : ℝ) / compositeDenominator m n := by
  rw [compositePolynomial_integer_form, coeff_C_mul, coeff_map]
  exact mul_comm _ _

theorem inputPolynomial_coeff (d : Fin 8 →₀ ℕ) :
    coeff d V180.inputPolynomial = ((coeff d rawInputPolynomial : ℤ) : ℝ) := by
  rw [inputPolynomial_integer_form, coeff_map]
  rfl

/-- There is exactly one common profile denominator, because Q is unnormalized. -/
theorem physicalCrossGradient_integer_form {m n : ℕ}
    (b : ShellIndex m) (i j : ShellIndex n) (r : Fin 8) :
    physicalCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r =
      C ((compositeDenominator m n)⁻¹) *
        map (Int.castRingHom ℝ) (rawCompositeCrossGradient b.1 i.1 j.1 r) := by
  simp only [physicalCrossGradient, compositePolynomial_integer_form,
    inputPolynomial_integer_form, pderiv_C_mul, pderiv_map,
    rawCompositeCrossGradient, map_sub, map_mul]
  ring

theorem physicalCrossGradient_coeff {m n : ℕ}
    (b : ShellIndex m) (i j : ShellIndex n) (r : Fin 8) (d : Fin 8 →₀ ℕ) :
    coeff d (physicalCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r) =
      ((coeff d (rawCompositeCrossGradient b.1 i.1 j.1 r) : ℤ) : ℝ) / compositeDenominator m n := by
  rw [physicalCrossGradient_integer_form, coeff_C_mul, coeff_map]
  exact mul_comm _ _

/-- Exact integral coefficient formula with the orthonormal covector factor. -/
theorem compositeCrossGradient_integer_coeff {m n : ℕ}
    (b : ShellIndex m) (i j : ShellIndex n) (r : Fin 8) (d : Fin 8 →₀ ℕ) :
    coeff d (V181.compositeCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r) =
      clockCoordinateScale r *
        (((coeff d (rawCompositeCrossGradient b.1 i.1 j.1 r) : ℤ) : ℝ) / compositeDenominator m n *
          d.prod (fun s k => clockCoordinateScale s ^ k)) := by
  rw [compositeCrossGradient_coeff, physicalCrossGradient_coeff]

/-- Any nonzero raw integer coefficient gives the same positive PB-coordinate gap. -/
theorem physicalCrossGradient_coeff_gap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (b : ShellIndex m) (i j : ShellIndex n) (r : Fin 8) (d : Fin 8 →₀ ℕ)
    (hd : coeff d (rawCompositeCrossGradient b.1 i.1 j.1 r) ≠ 0) :
    (compositeDenominator m n)⁻¹ ≤
      |coeff d (physicalCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r)| := by
  have hz : (1 : ℤ) ≤ |coeff d (rawCompositeCrossGradient b.1 i.1 j.1 r)| := by
    have h₁ := abs_nonneg (coeff d (rawCompositeCrossGradient b.1 i.1 j.1 r))
    have h₂ := abs_ne_zero.mpr hd
    omega
  have hzR : (1 : ℝ) ≤ |((coeff d (rawCompositeCrossGradient b.1 i.1 j.1 r) : ℤ) : ℝ)| := by
    exact_mod_cast hz
  rw [physicalCrossGradient_coeff, abs_div, abs_of_pos (compositeDenominator_pos hm hn)]
  simpa only [one_div] using div_le_div_of_nonneg_right hzR (compositeDenominator_pos hm hn).le

/-- Actual whole-sphere nonmatch has at least one separated PB coefficient. -/
theorem actual_physical_coefficient_separation
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    ∃ r : Fin 8, ∃ d : Fin 8 →₀ ℕ,
      (compositeDenominator m n)⁻¹ ≤
        |coeff d (physicalCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r)| := by
  obtain ⟨r, hr⟩ := exists_physicalCrossGradient_ne_zero_of_not_outerProfileMatch
    n hn m hm b i j h
  have hrZ : rawCompositeCrossGradient b.1 i.1 j.1 r ≠ 0 := by
    intro hz
    apply hr
    rw [physicalCrossGradient_integer_form, hz, map_zero, mul_zero]
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hrZ
  exact ⟨r, d, physicalCrossGradient_coeff_gap hm hn b i j r d hd⟩

/-- Explicit positive orthonormal arithmetic separation for every actual positive
shell triple off the exact V158 whole-sphere profile relation. The universal
constant and shell powers follow from the literal arithmetic and metric maps. -/
theorem actual_orthonormal_coefficient_separation
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    ∃ r : Fin 8, ∃ d : Fin 8 →₀ ℕ,
      (6^16 * (12^4 * (m : ℝ) * (n : ℝ))^8)⁻¹ ≤
        |coeff d (V181.compositeCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r)| := by
  obtain ⟨r, d, hd⟩ := actual_physical_coefficient_separation n hn m hm b i j h
  have hgap : 0 < (compositeDenominator m n)⁻¹ := inv_pos.mpr (compositeDenominator_pos hm hn)
  have hd0 : coeff d (physicalCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hgap hd)
  refine ⟨r, d, ?_⟩
  calc
    (6^16 * (12^4 * (m : ℝ) * (n : ℝ))^8)⁻¹ =
        (1/6:ℝ)^16 * (compositeDenominator m n)⁻¹ := by
      simp only [compositeDenominator, compositeVectorDenominator, mul_inv_rev, inv_pow, one_div]
      ring
    _ ≤ (1/6:ℝ)^16 *
        |coeff d (physicalCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r)| :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ |coeff d (V181.compositeCrossGradient (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) r)| :=
      compositeCrossGradient_coeff_lower _ _ _ r d hd0

end DesertOctavian.V183
