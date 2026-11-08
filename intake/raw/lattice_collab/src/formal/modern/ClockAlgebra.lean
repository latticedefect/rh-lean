import OctavianTypes

/-! Coordinate algebra connected to the original integer multiplication.
The field-norm coordinate polynomial is named explicitly; this file does not
assert an identification with an abstract cyclotomic number field. -/
namespace DesertOctavian


def star {R : Type*} [CommRing R] (u v : Fin 8 → R) : Fin 8 → R :=
  ![(1) * u 0 * v 0 + (-2) * u 1 * v 1 + (-3) * u 2 * v 2 + (-6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (-3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (1) * u 5 * v 4 + (3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (-2) * u 3 * v 1 + (1) * u 4 * v 6 + (2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (-1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (1) * u 4 * v 7 + (-1) * u 5 * v 6 + (1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (-3) * u 2 * v 6 + (-6) * u 3 * v 7 + (1) * u 4 * v 0 + (-2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (-1) * u 1 * v 4 + (-3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (-3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (-2) * u 1 * v 7 + (1) * u 2 * v 4 + (-2) * u 3 * v 5 + (-1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (-1) * u 4 * v 3 + (-1) * u 5 * v 2 + (-1) * u 6 * v 1 + (1) * u 7 * v 0]

def fieldMul {R : Type*} [CommRing R] (u v : Fin 8 → R) : Fin 8 → R :=
  ![(1) * u 0 * v 0 + (2) * u 1 * v 1 + (3) * u 2 * v 2 + (6) * u 3 * v 3 + (-1) * u 4 * v 4 + (-2) * u 5 * v 5 + (-3) * u 6 * v 6 + (-6) * u 7 * v 7,
    (1) * u 0 * v 1 + (1) * u 1 * v 0 + (3) * u 2 * v 3 + (3) * u 3 * v 2 + (-1) * u 4 * v 5 + (-1) * u 5 * v 4 + (-3) * u 6 * v 7 + (-3) * u 7 * v 6,
    (1) * u 0 * v 2 + (2) * u 1 * v 3 + (1) * u 2 * v 0 + (2) * u 3 * v 1 + (-1) * u 4 * v 6 + (-2) * u 5 * v 7 + (-1) * u 6 * v 4 + (-2) * u 7 * v 5,
    (1) * u 0 * v 3 + (1) * u 1 * v 2 + (1) * u 2 * v 1 + (1) * u 3 * v 0 + (-1) * u 4 * v 7 + (-1) * u 5 * v 6 + (-1) * u 6 * v 5 + (-1) * u 7 * v 4,
    (1) * u 0 * v 4 + (2) * u 1 * v 5 + (3) * u 2 * v 6 + (6) * u 3 * v 7 + (1) * u 4 * v 0 + (2) * u 5 * v 1 + (3) * u 6 * v 2 + (6) * u 7 * v 3,
    (1) * u 0 * v 5 + (1) * u 1 * v 4 + (3) * u 2 * v 7 + (3) * u 3 * v 6 + (1) * u 4 * v 1 + (1) * u 5 * v 0 + (3) * u 6 * v 3 + (3) * u 7 * v 2,
    (1) * u 0 * v 6 + (2) * u 1 * v 7 + (1) * u 2 * v 4 + (2) * u 3 * v 5 + (1) * u 4 * v 2 + (2) * u 5 * v 3 + (1) * u 6 * v 0 + (2) * u 7 * v 1,
    (1) * u 0 * v 7 + (1) * u 1 * v 6 + (1) * u 2 * v 5 + (1) * u 3 * v 4 + (1) * u 4 * v 3 + (1) * u 5 * v 2 + (1) * u 6 * v 1 + (1) * u 7 * v 0]

def normSq {R : Type*} [CommRing R] (u : Fin 8 → R) : R :=
  u 0 ^ 2 + 2 * u 1 ^ 2 + 3 * u 2 ^ 2 + 6 * u 3 ^ 2 + u 4 ^ 2 + 2 * u 5 ^ 2 + 3 * u 6 ^ 2 + 6 * u 7 ^ 2


def octConj {R : Type*} [CommRing R] (u : Fin 8 → R) : Fin 8 → R :=
  ![u 0, -u 1, -u 2, -u 3, -u 4, -u 5, -u 6, -u 7]

def fieldConj {R : Type*} [CommRing R] (u : Fin 8 → R) : Fin 8 → R :=
  ![u 0, u 1, u 2, u 3, -u 4, -u 5, -u 6, -u 7]

def cm2 {R : Type*} [CommRing R] (u : Fin 8 → R) : R :=
  2*u 0*u 1+6*u 2*u 3+2*u 4*u 5+6*u 6*u 7

def cm3 {R : Type*} [CommRing R] (u : Fin 8 → R) : R :=
  2*u 0*u 2+4*u 1*u 3+2*u 4*u 6+4*u 5*u 7

def cm6 {R : Type*} [CommRing R] (u : Fin 8 → R) : R :=
  2*u 0*u 3+2*u 1*u 2+2*u 4*u 7+2*u 5*u 6

def fieldNormPoly {R : Type*} [CommRing R] (u : Fin 8 → R) : R :=
  (normSq u^2+2*cm2 u^2-3*cm3 u^2-6*cm6 u^2)^2
    -8*(normSq u*cm2 u-3*cm3 u*cm6 u)^2

def castZ (u : VecZ) : VecR := fun i => (u i : ℝ)
def castQ (u : VecQ) : VecR := fun i => (u i : ℝ)
abbrev starR : VecR → VecR → VecR := star
abbrev normR : VecR → ℝ := normSq
abbrev fieldNormR : VecR → ℝ := fieldNormPoly

theorem star_int_eq (u v : VecZ) : star u v = Generations.starZ u v := rfl
theorem fieldMul_int_eq (u v : VecZ) : fieldMul u v = Generations.fieldZ u v := rfl
theorem normSq_int_eq (u : VecZ) : normSq u = Generations.normZ u := rfl

theorem star_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : Fin 8 → R) :
    star (fun i => f (u i)) (fun i => f (v i)) = fun i => f (star u v i) := by
  funext i
  fin_cases i <;>
    simp only [star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, map_neg, map_ofNat, map_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]

theorem fieldMul_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : Fin 8 → R) :
    fieldMul (fun i => f (u i)) (fun i => f (v i)) = fun i => f (fieldMul u v i) := by
  funext i
  fin_cases i <;>
    simp only [fieldMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, map_neg, map_ofNat, map_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]

theorem normSq_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Fin 8 → R) :
    normSq (fun i => f (u i)) = f (normSq u) := by
  simp only [normSq, map_add, map_mul, map_pow, map_ofNat]

theorem fieldNormPoly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Fin 8 → R) :
    fieldNormPoly (fun i => f (u i)) = f (fieldNormPoly u) := by
  simp only [fieldNormPoly, normSq, cm2, cm3, cm6,
    map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem star_intCast (u v : VecZ) :
    starR (castZ u) (castZ v) = castZ (Generations.starZ u v) :=
  star_map (Int.castRingHom ℝ) u v

theorem fieldMul_intCast (u v : VecZ) :
    fieldMul (castZ u) (castZ v) = castZ (Generations.fieldZ u v) :=
  fieldMul_map (Int.castRingHom ℝ) u v

theorem normSq_intCast (u : VecZ) : normR (castZ u) = (Generations.normZ u : ℝ) :=
  normSq_map (Int.castRingHom ℝ) u

theorem star_ratCast (u v : VecQ) : starR (castQ u) (castQ v) = castQ (star u v) :=
  star_map (Rat.castHom ℝ) u v

theorem fieldMul_ratCast (u v : VecQ) :
    fieldMul (castQ u) (castQ v) = castQ (fieldMul u v) :=
  fieldMul_map (Rat.castHom ℝ) u v

theorem normSq_ratCast (u : VecQ) : normR (castQ u) = ((normSq u : ℚ) : ℝ) :=
  normSq_map (Rat.castHom ℝ) u

theorem fieldNormPoly_ratCast (u : VecQ) :
    fieldNormR (castQ u) = ((fieldNormPoly u : ℚ) : ℝ) :=
  fieldNormPoly_map (Rat.castHom ℝ) u

theorem normSq_star {R : Type*} [CommRing R] (u v : Fin 8 → R) :
    normSq (star u v) = normSq u * normSq v := by
  simp only [normSq, star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem normSq_octConj {R : Type*} [CommRing R] (u : Fin 8 → R) :
    normSq (octConj u) = normSq u := by
  simp only [normSq, octConj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem octConj_involutive {R : Type*} [CommRing R] (u : Fin 8 → R) :
    octConj (octConj u) = u := by
  funext i
  fin_cases i <;> simp [octConj]

theorem star_octConj_left {R : Type*} [CommRing R] (u v : Fin 8 → R) :
    star (octConj u) (star u v) = normSq u • v := by
  funext i
  fin_cases i <;>
    simp only [star, octConj, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem star_octConj_right {R : Type*} [CommRing R] (u v : Fin 8 → R) :
    star u (star (octConj u) v) = normSq u • v := by
  simpa only [octConj_involutive, normSq_octConj] using
    (star_octConj_left (octConj u) v)

theorem fieldModulus_coordinates {R : Type*} [CommRing R] (u : Fin 8 → R) :
    fieldMul u (fieldConj u) = ![normSq u, cm2 u, cm3 u, cm6 u, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;>
    simp only [fieldMul, fieldConj, normSq, cm2, cm3, cm6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem star_smul_left {R : Type*} [CommRing R] (a : R) (u v : Fin 8 → R) :
    star (a • u) v = a • star u v := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem star_smul_right {R : Type*} [CommRing R] (a : R) (u v : Fin 8 → R) :
    star u (a • v) = a • star u v := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem star_add_right {R : Type*} [CommRing R] (u v w : Fin 8 → R) :
    star u (v+w) = star u v+star u w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem normSq_smul {R : Type*} [CommRing R] (a : R) (u : Fin 8 → R) :
    normSq (a • u) = a^2 * normSq u := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul]
  ring

theorem cm2_smul {R : Type*} [CommRing R] (a : R) (u : Fin 8 → R) :
    cm2 (a • u) = a^2 * cm2 u := by
  simp only [cm2, Pi.smul_apply, smul_eq_mul]
  ring

theorem cm3_smul {R : Type*} [CommRing R] (a : R) (u : Fin 8 → R) :
    cm3 (a • u) = a^2 * cm3 u := by
  simp only [cm3, Pi.smul_apply, smul_eq_mul]
  ring

theorem cm6_smul {R : Type*} [CommRing R] (a : R) (u : Fin 8 → R) :
    cm6 (a • u) = a^2 * cm6 u := by
  simp only [cm6, Pi.smul_apply, smul_eq_mul]
  ring

theorem fieldNormPoly_smul {R : Type*} [CommRing R] (a : R) (u : Fin 8 → R) :
    fieldNormPoly (a • u) = a^8 * fieldNormPoly u := by
  simp only [fieldNormPoly, normSq_smul, cm2_smul, cm3_smul, cm6_smul]
  ring

theorem fieldNormPoly_neg {R : Type*} [CommRing R] (u : Fin 8 → R) :
    fieldNormPoly (-u) = fieldNormPoly u := by
  have hn : (-1 : R)^8 = 1 := by ring
  simpa only [neg_one_smul, hn, one_mul] using fieldNormPoly_smul (-1 : R) u

theorem fieldNormPoly_star_neg_left {R : Type*} [CommRing R] (u v : Fin 8 → R) :
    fieldNormPoly (star (-u) v) = fieldNormPoly (star u v) := by
  have h := star_smul_left (-1 : R) u v
  simp only [neg_one_smul] at h
  rw [h, fieldNormPoly_neg]

theorem normSq_nonneg (u : VecR) : 0 ≤ normSq u := by
  unfold normSq
  positivity

theorem normSq_eq_zero_iff (u : VecR) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi : u i ^ 2 = 0 := by
      unfold normSq at h
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2),
          sq_nonneg (u 3), sq_nonneg (u 4), sq_nonneg (u 5),
          sq_nonneg (u 6), sq_nonneg (u 7)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    norm_num [normSq]

theorem normSq_pos (u : VecR) (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (Ne.symm ((normSq_eq_zero_iff u).not.mpr hu))

def leftLinear (u : VecR) : VecR →ₗ[ℝ] VecR where
  toFun := star u
  map_add' := star_add_right u
  map_smul' a v := star_smul_right a u v

noncomputable def leftRotate (u v : VecR) : VecR :=
  (Real.sqrt (normSq u))⁻¹ • star u v

noncomputable def leftRotateLinear (u : VecR) : VecR →ₗ[ℝ] VecR :=
  (Real.sqrt (normSq u))⁻¹ • leftLinear u

theorem leftRotateLinear_apply (u v : VecR) : leftRotateLinear u v = leftRotate u v := rfl

theorem leftRotate_norm (u v : VecR) (hu : 0 < normSq u) :
    normSq (leftRotate u v) = normSq v := by
  have hs : Real.sqrt (normSq u) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
  have hsq := Real.sq_sqrt hu.le
  rw [leftRotate, normSq_smul, normSq_star, inv_pow, hsq]
  field_simp [ne_of_gt hu]

theorem leftRotate_inverse (u v : VecR) (hu : 0 < normSq u) :
    leftRotate (octConj u) (leftRotate u v) = v := by
  have hs : Real.sqrt (normSq u) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
  have hsq := Real.sq_sqrt hu.le
  unfold leftRotate
  rw [normSq_octConj, star_smul_right, star_octConj_left]
  simp only [smul_smul]
  have h : (Real.sqrt (normSq u))⁻¹ *
      ((Real.sqrt (normSq u))⁻¹ * normSq u) = 1 := by
    calc
      _ = ((Real.sqrt (normSq u))⁻¹)^2 * normSq u := by ring
      _ = 1 := by rw [inv_pow, hsq, inv_mul_cancel₀ (ne_of_gt hu)]
  rw [h, one_smul]

theorem leftRotate_inverse_right (u v : VecR) (hu : 0 < normSq u) :
    leftRotate u (leftRotate (octConj u) v) = v := by
  simpa only [octConj_involutive] using
    leftRotate_inverse (octConj u) v (by simpa only [normSq_octConj] using hu)

theorem fieldNormPoly_leftRotate (u v : VecR) (hu : 0 < normSq u) :
    fieldNormPoly (leftRotate u v) = fieldNormPoly (star u v) / normSq u^4 := by
  have hs : Real.sqrt (normSq u) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
  have hsq := Real.sq_sqrt hu.le
  have h8 : (Real.sqrt (normSq u))^8 = normSq u^4 := by
    calc
      _ = ((Real.sqrt (normSq u))^2)^4 := by ring
      _ = _ := by rw [hsq]
  rw [leftRotate, fieldNormPoly_smul, inv_pow, h8]
  exact mul_comm _ _

theorem leftRotate_add (u v w : VecR) :
    leftRotate u (v+w) = leftRotate u v+leftRotate u w :=
  (leftRotateLinear u).map_add v w

theorem leftRotate_smul (u : VecR) (a : ℝ) (v : VecR) :
    leftRotate u (a • v) = a • leftRotate u v :=
  (leftRotateLinear u).map_smul a v

theorem octConj_intCast (u : VecZ) : octConj (castZ u) = castZ (octConj u) := by
  funext i
  fin_cases i <;>
    simp only [octConj, castZ, Int.cast_neg, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]

/-- Squared modulus of one real-coordinate complex embedding. -/
def embeddingModulus (a b : ℝ) (u : VecR) : ℝ :=
  (u 0+a*u 1+b*u 2+(a*b)*u 3)^2 +
    (u 4+a*u 5+b*u 6+(a*b)*u 7)^2

theorem embeddingModulus_nonneg (a b : ℝ) (u : VecR) :
    0 ≤ embeddingModulus a b u := by
  unfold embeddingModulus
  positivity

theorem embeddingModulus_coordinates (a b : ℝ) (u : VecR)
    (ha : a^2=2) (hb : b^2=3) :
    embeddingModulus a b u = normSq u+a*cm2 u+b*cm3 u+(a*b)*cm6 u := by
  unfold embeddingModulus normSq cm2 cm3 cm6
  ring_nf
  rw [ha, hb]
  ring

theorem four_moduli_product (a b n c₂ c₃ c₆ : ℝ)
    (ha : a^2=2) (hb : b^2=3) :
    (n+a*c₂+b*c₃+(a*b)*c₆) * (n+a*c₂-b*c₃-(a*b)*c₆) *
      (n-a*c₂+b*c₃-(a*b)*c₆) * (n-a*c₂-b*c₃+(a*b)*c₆) =
    (n^2+2*c₂^2-3*c₃^2-6*c₆^2)^2-8*(n*c₂-3*c₃*c₆)^2 := by
  have ha4 : a^4=4 := by nlinarith [sq_nonneg (a^2-2)]
  have hb4 : b^4=9 := by nlinarith [sq_nonneg (b^2-3)]
  ring_nf
  rw [ha, hb, ha4, hb4]
  ring

theorem fieldNormPoly_factorization (u : VecR) :
    fieldNormPoly u =
      embeddingModulus (Real.sqrt 2) (Real.sqrt 3) u *
      embeddingModulus (Real.sqrt 2) (-Real.sqrt 3) u *
      embeddingModulus (-Real.sqrt 2) (Real.sqrt 3) u *
      embeddingModulus (-Real.sqrt 2) (-Real.sqrt 3) u := by
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hn2 : (-Real.sqrt 2)^2=2 := by simpa only [neg_sq] using h2
  have hn3 : (-Real.sqrt 3)^2=3 := by simpa only [neg_sq] using h3
  rw [embeddingModulus_coordinates _ _ _ h2 h3,
    embeddingModulus_coordinates _ _ _ h2 hn3,
    embeddingModulus_coordinates _ _ _ hn2 h3,
    embeddingModulus_coordinates _ _ _ hn2 hn3]
  convert (four_moduli_product (Real.sqrt 2) (Real.sqrt 3)
    (normSq u) (cm2 u) (cm3 u) (cm6 u) h2 h3).symm using 1
  ring

theorem fieldNormPoly_nonneg (u : VecR) : 0 ≤ fieldNormPoly u := by
  rw [fieldNormPoly_factorization]
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (embeddingModulus_nonneg _ _ _) (embeddingModulus_nonneg _ _ _))
    (embeddingModulus_nonneg _ _ _)) (embeddingModulus_nonneg _ _ _)

/-- The height clock on the explicit coordinate field-norm polynomial. -/
noncomputable def coordinatePhase (t : ℝ) (u : VecR) : ℂ :=
  Complex.exp (Complex.I * ((-(t/8)*Real.log (fieldNormPoly u) : ℝ) : ℂ))

theorem coordinatePhase_smul (t a : ℝ) (u : VecR)
    (ha : 0 < a) (hu : fieldNormPoly u ≠ 0) :
    coordinatePhase t (a • u) =
      Complex.exp (Complex.I * ((-t*Real.log a : ℝ) : ℂ)) * coordinatePhase t u := by
  have hl : Real.log (fieldNormPoly (a • u)) =
      8*Real.log a+Real.log (fieldNormPoly u) := by
    rw [fieldNormPoly_smul, Real.log_mul (pow_ne_zero 8 (ne_of_gt ha)) hu,
      Real.log_pow]
    norm_num
  unfold coordinatePhase
  rw [hl]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem two_step_radial_identity (x z y : VecR) (n : ℝ)
    (hx : normSq x=n) (hz : normSq z=n) (hn : 0<n) :
    star x (star z y) = n • leftRotate x (leftRotate z y) := by
  have hsq := Real.sq_sqrt hn.le
  unfold leftRotate
  rw [hx, hz, star_smul_right]
  simp only [smul_smul]
  have hc : n * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) = 1 := by
    calc
      _ = n * ((Real.sqrt n)⁻¹)^2 := by ring
      _ = 1 := by rw [inv_pow, hsq, mul_inv_cancel₀ (ne_of_gt hn)]
  rw [hc, one_smul]

theorem coordinatePhase_two_step (t : ℝ) (x z y : VecR) (n : ℝ)
    (hx : normSq x=n) (hz : normSq z=n) (hn : 0<n)
    (hy : fieldNormPoly (star x (star z y)) ≠ 0) :
    coordinatePhase t (star x (star z y)) =
      Complex.exp (Complex.I * ((-t*Real.log n : ℝ) : ℂ)) *
        coordinatePhase t (leftRotate x (leftRotate z y)) := by
  have hv : fieldNormPoly (leftRotate x (leftRotate z y)) ≠ 0 := by
    intro h
    apply hy
    rw [two_step_radial_identity x z y n hx hz hn, fieldNormPoly_smul, h, mul_zero]
  rw [two_step_radial_identity x z y n hx hz hn]
  exact coordinatePhase_smul t n _ hn hv

theorem fieldNormPoly_eq_zero_iff (u : VecR) :
    fieldNormPoly u = 0 ↔
      embeddingModulus (Real.sqrt 2) (Real.sqrt 3) u = 0 ∨
      embeddingModulus (Real.sqrt 2) (-Real.sqrt 3) u = 0 ∨
      embeddingModulus (-Real.sqrt 2) (Real.sqrt 3) u = 0 ∨
      embeddingModulus (-Real.sqrt 2) (-Real.sqrt 3) u = 0 := by
  rw [fieldNormPoly_factorization]
  simp only [mul_eq_zero]
  tauto

theorem embeddingModulus_eq_zero_iff (a b : ℝ) (u : VecR) :
    embeddingModulus a b u = 0 ↔
      (u 0+a*u 1+b*u 2+(a*b)*u 3 = 0 ∧
       u 4+a*u 5+b*u 6+(a*b)*u 7 = 0) := by
  unfold embeddingModulus
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (u 0+a*u 1+b*u 2+(a*b)*u 3),
      sq_nonneg (u 4+a*u 5+b*u 6+(a*b)*u 7)]
  · rintro ⟨hr,hi⟩
    rw [hr, hi]
    norm_num

theorem continuous_fieldNormPoly : Continuous (fieldNormPoly : VecR → ℝ) := by
  unfold fieldNormPoly normSq cm2 cm3 cm6
  fun_prop

theorem continuous_leftRotate (u : VecR) : Continuous (leftRotate u) :=
  (leftRotateLinear u).continuous_of_finiteDimensional

theorem coordinatePhase_even (t : ℝ) (u : VecR) :
    coordinatePhase t (-u) = coordinatePhase t u := by
  unfold coordinatePhase
  rw [fieldNormPoly_neg]

theorem fieldNormPoly_intCast (u : VecZ) :
    fieldNormR (castZ u) = ((fieldNormPoly u : ℤ) : ℝ) :=
  fieldNormPoly_map (Int.castRingHom ℝ) u

end DesertOctavian

#print axioms DesertOctavian.star_int_eq
#print axioms DesertOctavian.fieldMul_int_eq
#print axioms DesertOctavian.normSq_int_eq
#print axioms DesertOctavian.star_intCast
#print axioms DesertOctavian.fieldMul_intCast
#print axioms DesertOctavian.normSq_intCast
#print axioms DesertOctavian.star_ratCast
#print axioms DesertOctavian.fieldMul_ratCast
#print axioms DesertOctavian.normSq_ratCast
#print axioms DesertOctavian.fieldNormPoly_ratCast
#print axioms DesertOctavian.normSq_star
#print axioms DesertOctavian.star_octConj_left
#print axioms DesertOctavian.star_octConj_right
#print axioms DesertOctavian.fieldModulus_coordinates
#print axioms DesertOctavian.fieldNormPoly_smul
#print axioms DesertOctavian.fieldNormPoly_star_neg_left
#print axioms DesertOctavian.normSq_eq_zero_iff
#print axioms DesertOctavian.leftRotate_norm
#print axioms DesertOctavian.leftRotate_inverse
#print axioms DesertOctavian.leftRotate_inverse_right
#print axioms DesertOctavian.fieldNormPoly_leftRotate
#print axioms DesertOctavian.fieldNormPoly_factorization
#print axioms DesertOctavian.fieldNormPoly_nonneg
#print axioms DesertOctavian.fieldNormPoly_eq_zero_iff
#print axioms DesertOctavian.embeddingModulus_eq_zero_iff
#print axioms DesertOctavian.continuous_fieldNormPoly
#print axioms DesertOctavian.coordinatePhase_smul
#print axioms DesertOctavian.two_step_radial_identity
#print axioms DesertOctavian.coordinatePhase_two_step
