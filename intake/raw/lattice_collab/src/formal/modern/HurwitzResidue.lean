import HurwitzOrder

/-! Matrix residues of the actual rational Hurwitz order. -/
namespace DesertOctavian.V173
open DesertOctavian.V172

theorem hurwitzEmbed_injective : Function.Injective hurwitzEmbed := by
  intro c d h
  have h0 := congrArg (fun q : Q => q.re) h
  have h1 := congrArg (fun q : Q => q.imI) h
  have h2 := congrArg (fun q : Q => q.imJ) h
  have h3 := congrArg (fun q : Q => q.imK) h
  simp only [hurwitzEmbed] at h0 h1 h2 h3
  have he3 : c 3 = d 3 := by exact_mod_cast (show (c 3 : ℚ) = d 3 by linarith)
  funext i
  fin_cases i
  · exact_mod_cast (show (c 0 : ℚ) = d 0 by linarith)
  · exact_mod_cast (show (c 1 : ℚ) = d 1 by linarith)
  · exact_mod_cast (show (c 2 : ℚ) = d 2 by linarith)
  · exact he3

noncomputable def hurwitzCoordinates (q : Q) : IVec := by
  classical
  exact if h : IsHurwitz q then Classical.choose h else 0

theorem hurwitzCoordinates_embed (c : IVec) :
    hurwitzCoordinates (hurwitzEmbed c) = c := by
  have h : IsHurwitz (hurwitzEmbed c) := ⟨c, rfl⟩
  apply hurwitzEmbed_injective
  simpa only [hurwitzCoordinates, dif_pos h] using Classical.choose_spec h

def halfMod (m : ℕ) : ZMod m := ((m + 1) / 2 : ℕ)

theorem two_mul_halfMod {m : ℕ} (hm : Odd m) : (2 : ZMod m) * halfMod m = 1 := by
  obtain ⟨k, hk⟩ := hm
  have hn : 2 * ((m + 1) / 2) = m + 1 := by omega
  have hc := congrArg (fun n : ℕ => (n : ZMod m)) hn
  simpa [halfMod] using hc

def basisReduce (m : ℕ) (c : IVec) : Quaternion (ZMod m) :=
  ⟨(c 0 : ZMod m) + c 3 * halfMod m,
   (c 1 : ZMod m) + c 3 * halfMod m,
   (c 2 : ZMod m) + c 3 * halfMod m,
   c 3 * halfMod m⟩

noncomputable def residueQuaternion (m : ℕ) (q : Q) : Quaternion (ZMod m) :=
  basisReduce m (hurwitzCoordinates q)

def quaternionMatrix {R : Type*} [CommRing R] (A B : R) (q : Quaternion R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![q.re + A * q.imJ + B * q.imK, q.imI + B * q.imJ - A * q.imK;
     -q.imI + B * q.imJ - A * q.imK, q.re - A * q.imJ - B * q.imK]

noncomputable def residueMatrix (m : ℕ) (A B : ZMod m) (q : Q) :
    Matrix (Fin 2) (Fin 2) (ZMod m) :=
  quaternionMatrix A B (residueQuaternion m q)

theorem residueQuaternion_embed (m : ℕ) (c : IVec) :
    residueQuaternion m (hurwitzEmbed c) = basisReduce m c := by
  simp only [residueQuaternion, hurwitzCoordinates_embed]

theorem residueQuaternion_integerQ {m : ℕ} (hm : Odd m) (v : IVec) :
    residueQuaternion m (integerQ v) = ⟨v 0, v 1, v 2, v 3⟩ := by
  have hv : integerQ v = hurwitzEmbed ![v 0-v 3, v 1-v 3, v 2-v 3, 2*v 3] := by
    ext <;> simp [integerQ, hurwitzEmbed]
  rw [hv, residueQuaternion_embed]
  have hh := two_mul_halfMod hm
  ext <;> simp [basisReduce] <;> linear_combination (v 3 : ZMod m) * hh

theorem residueMatrix_integerQ {m : ℕ} {A B : ZMod m} (hm : Odd m) (v : IVec) :
    residueMatrix m A B (integerQ v) =
      !![(v 0 : ZMod m) + A * v 2 + B * v 3, (v 1 : ZMod m) + B * v 2 - A * v 3;
         -(v 1 : ZMod m) + B * v 2 - A * v 3, (v 0 : ZMod m) - A * v 2 - B * v 3] := by
  rw [residueMatrix, residueQuaternion_integerQ hm]
  rfl

theorem residueQuaternion_add {m : ℕ} {a b : Q} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    residueQuaternion m (a + b) = residueQuaternion m a + residueQuaternion m b := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have he : hurwitzEmbed c + hurwitzEmbed d = hurwitzEmbed (c + d) := by
    ext <;> simp [hurwitzEmbed] <;> ring
  rw [he, residueQuaternion_embed, residueQuaternion_embed, residueQuaternion_embed]
  ext <;> simp [basisReduce] <;> ring

theorem residueQuaternion_sub {m : ℕ} {a b : Q} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    residueQuaternion m (a - b) = residueQuaternion m a - residueQuaternion m b := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have he : hurwitzEmbed c - hurwitzEmbed d = hurwitzEmbed (c - d) := by
    ext <;> simp [hurwitzEmbed] <;> ring
  rw [he, residueQuaternion_embed, residueQuaternion_embed, residueQuaternion_embed]
  ext <;> simp [basisReduce] <;> ring

theorem basisReduce_mul {m : ℕ} (hm : Odd m) (c d : IVec) :
    basisReduce m (hurwitzMul c d) = basisReduce m c * basisReduce m d := by
  have hh := two_mul_halfMod hm
  ext <;> simp [basisReduce, hurwitzMul]
  · linear_combination ((c 1 : ZMod m)*d 2 + c 1*d 3 - c 2*d 1 + c 3*d 2 +
      c 3*d 3*halfMod m + c 3*d 3) * hh
  · linear_combination ((c 1 : ZMod m)*d 2 - c 2*d 1 - c 2*d 3 - c 3*d 1 +
      c 3*d 2 - c 3*d 3*halfMod m) * hh
  · linear_combination ((c 1 : ZMod m)*d 2 + c 1*d 3 - c 2*d 1 - c 2*d 3 -
      c 3*d 1 - c 3*d 3*halfMod m) * hh
  · linear_combination ((c 1 : ZMod m)*d 2 - c 2*d 1 - c 3*d 3*halfMod m) * hh

theorem residueQuaternion_mul {m : ℕ} (hm : Odd m) {a b : Q}
    (ha : IsHurwitz a) (hb : IsHurwitz b) :
    residueQuaternion m (a * b) = residueQuaternion m a * residueQuaternion m b := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  rw [← hurwitzEmbed_mul, residueQuaternion_embed, residueQuaternion_embed,
    residueQuaternion_embed, basisReduce_mul hm]

theorem quaternionMatrix_add {R : Type*} [CommRing R] (A B : R) (a b : Quaternion R) :
    quaternionMatrix A B (a + b) = quaternionMatrix A B a + quaternionMatrix A B b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix] <;> ring

theorem quaternionMatrix_sub {R : Type*} [CommRing R] (A B : R) (a b : Quaternion R) :
    quaternionMatrix A B (a - b) = quaternionMatrix A B a - quaternionMatrix A B b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix] <;> ring

theorem quaternionMatrix_mul {R : Type*} [CommRing R] {A B : R}
    (hAB : A ^ 2 + B ^ 2 = -1) (a b : Quaternion R) :
    quaternionMatrix A B (a * b) = quaternionMatrix A B a * quaternionMatrix A B b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(b.imJ*a.imJ + b.imK*a.imK) * hAB
  · linear_combination (-b.imJ*a.imK + b.imK*a.imJ) * hAB
  · linear_combination -(-b.imJ*a.imK + b.imK*a.imJ) * hAB
  · linear_combination -(b.imJ*a.imJ + b.imK*a.imK) * hAB

theorem residueMatrix_add {m : ℕ} {A B : ZMod m} {a b : Q}
    (ha : IsHurwitz a) (hb : IsHurwitz b) :
    residueMatrix m A B (a + b) = residueMatrix m A B a + residueMatrix m A B b := by
  rw [residueMatrix, residueQuaternion_add ha hb, quaternionMatrix_add]
  rfl

theorem residueMatrix_sub {m : ℕ} {A B : ZMod m} {a b : Q}
    (ha : IsHurwitz a) (hb : IsHurwitz b) :
    residueMatrix m A B (a - b) = residueMatrix m A B a - residueMatrix m A B b := by
  rw [residueMatrix, residueQuaternion_sub ha hb, quaternionMatrix_sub]
  rfl

theorem residueMatrix_mul {m : ℕ} {A B : ZMod m} (hm : Odd m)
    (hAB : A ^ 2 + B ^ 2 = -1) {a b : Q} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    residueMatrix m A B (a * b) = residueMatrix m A B a * residueMatrix m A B b := by
  rw [residueMatrix, residueQuaternion_mul hm ha hb, quaternionMatrix_mul hAB]
  rfl

theorem quaternionMatrix_det {R : Type*} [CommRing R] {A B : R}
    (hAB : A ^ 2 + B ^ 2 = -1) (q : Quaternion R) :
    (quaternionMatrix A B q).det = Quaternion.normSq q := by
  simp [quaternionMatrix, Matrix.det_fin_two, Quaternion.normSq_def']
  linear_combination -(q.imJ ^ 2 + q.imK ^ 2) * hAB

theorem basisReduce_normSq {m : ℕ} (hm : Odd m) (c : IVec) :
    Quaternion.normSq (basisReduce m c) = (normForm c : ZMod m) := by
  have hh := two_mul_halfMod hm
  simp [basisReduce, Quaternion.normSq_def', normForm]
  linear_combination (c 3 : ZMod m) *
    (c 0 + c 1 + c 2 + 2*c 3*halfMod m + c 3) * hh

theorem residueMatrix_det {m : ℕ} {A B : ZMod m} (hm : Odd m)
    (hAB : A ^ 2 + B ^ 2 = -1) {q : Q} (hq : IsHurwitz q)
    (n : ℤ) (hn : Quaternion.normSq q = (n : ℚ)) :
    (residueMatrix m A B q).det = (n : ZMod m) := by
  obtain ⟨c, rfl⟩ := hq
  have he : normForm c = n := by
    exact_mod_cast (normSq_hurwitzEmbed c).symm.trans hn
  rw [residueMatrix, residueQuaternion_embed, quaternionMatrix_det hAB,
    basisReduce_normSq hm, he]

theorem residueMatrix_intCast {m : ℕ} {A B : ZMod m} (hm : Odd m) (z : ℤ) :
    residueMatrix m A B (z : Q) = (z : Matrix (Fin 2) (Fin 2) (ZMod m)) := by
  have he : (z : Q) = integerQ ![z, 0, 0, 0] := by ext <;> simp [integerQ]
  rw [he, residueMatrix_integerQ hm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.intCast_apply]

theorem residueMatrix_natCast {m : ℕ} {A B : ZMod m} (hm : Odd m) (n : ℕ) :
    residueMatrix m A B (n : Q) = (n : Matrix (Fin 2) (Fin 2) (ZMod m)) := by
  simpa using (residueMatrix_intCast (A := A) (B := B) hm (n : ℤ))

end DesertOctavian.V173
