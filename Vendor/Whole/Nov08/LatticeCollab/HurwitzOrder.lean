import Mathlib

/-! The actual Hurwitz order inside Hamilton quaternions over the rationals. -/
namespace DesertOctavian.V172

open scoped Quaternion -- PORT: at our pin `Quaternion`'s component simp lemmas are scoped

abbrev Q := Quaternion ℚ
abbrev IVec := Fin 4 → ℤ

def integerQ (v : IVec) : Q := ⟨v 0, v 1, v 2, v 3⟩

@[simp] theorem integerQ_re (v : IVec) : (integerQ v).re = (v 0 : ℚ) := rfl -- PORT: projection lemma (simp no longer unfolds `integerQ` at our pin)
@[simp] theorem integerQ_imI (v : IVec) : (integerQ v).imI = (v 1 : ℚ) := rfl -- PORT: projection lemma (simp no longer unfolds `integerQ` at our pin)
@[simp] theorem integerQ_imJ (v : IVec) : (integerQ v).imJ = (v 2 : ℚ) := rfl -- PORT: projection lemma (simp no longer unfolds `integerQ` at our pin)
@[simp] theorem integerQ_imK (v : IVec) : (integerQ v).imK = (v 3 : ℚ) := rfl -- PORT: projection lemma (simp no longer unfolds `integerQ` at our pin)

def halfQ (v : IVec) : Q :=
  ⟨(v 0 : ℚ) + 1 / 2, (v 1 : ℚ) + 1 / 2,
    (v 2 : ℚ) + 1 / 2, (v 3 : ℚ) + 1 / 2⟩

@[simp] theorem halfQ_re (v : IVec) : (halfQ v).re = (v 0 : ℚ) + 1 / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `halfQ` at our pin)
@[simp] theorem halfQ_imI (v : IVec) : (halfQ v).imI = (v 1 : ℚ) + 1 / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `halfQ` at our pin)
@[simp] theorem halfQ_imJ (v : IVec) : (halfQ v).imJ = (v 2 : ℚ) + 1 / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `halfQ` at our pin)
@[simp] theorem halfQ_imK (v : IVec) : (halfQ v).imK = (v 3 : ℚ) + 1 / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `halfQ` at our pin)

def hurwitzEmbed (c : IVec) : Q :=
  ⟨(c 0 : ℚ) + (c 3 : ℚ) / 2, (c 1 : ℚ) + (c 3 : ℚ) / 2,
    (c 2 : ℚ) + (c 3 : ℚ) / 2, (c 3 : ℚ) / 2⟩

@[simp] theorem hurwitzEmbed_re (c : IVec) : (hurwitzEmbed c).re = (c 0 : ℚ) + (c 3 : ℚ) / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `hurwitzEmbed` at our pin)
@[simp] theorem hurwitzEmbed_imI (c : IVec) : (hurwitzEmbed c).imI = (c 1 : ℚ) + (c 3 : ℚ) / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `hurwitzEmbed` at our pin)
@[simp] theorem hurwitzEmbed_imJ (c : IVec) : (hurwitzEmbed c).imJ = (c 2 : ℚ) + (c 3 : ℚ) / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `hurwitzEmbed` at our pin)
@[simp] theorem hurwitzEmbed_imK (c : IVec) : (hurwitzEmbed c).imK = (c 3 : ℚ) / 2 := rfl -- PORT: projection lemma (simp no longer unfolds `hurwitzEmbed` at our pin)

def IsHurwitz (q : Q) : Prop := ∃ c : IVec, hurwitzEmbed c = q

def normForm (c : IVec) : ℤ :=
  c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 * (c 0 + c 1 + c 2) + c 3 ^ 2

theorem integerQ_isHurwitz (v : IVec) : IsHurwitz (integerQ v) := by
  refine ⟨![v 0 - v 3, v 1 - v 3, v 2 - v 3, 2 * v 3], ?_⟩
  ext <;> simp [hurwitzEmbed, integerQ]

theorem halfQ_isHurwitz (v : IVec) : IsHurwitz (halfQ v) := by
  refine ⟨![v 0 - v 3, v 1 - v 3, v 2 - v 3, 2 * v 3 + 1], ?_⟩
  ext <;> simp [hurwitzEmbed, halfQ] <;> ring

theorem isHurwitz_zero : IsHurwitz 0 := by
  refine ⟨0, ?_⟩
  ext <;> simp [hurwitzEmbed]

theorem isHurwitz_one : IsHurwitz 1 := by
  refine ⟨![1, 0, 0, 0], ?_⟩
  ext <;> simp [hurwitzEmbed]

theorem isHurwitz_add {a b : Q} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a + b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  refine ⟨c + d, ?_⟩
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [hurwitzEmbed] <;> ring`
  ext <;> simp <;> ring

theorem isHurwitz_neg {a : Q} (ha : IsHurwitz a) : IsHurwitz (-a) := by
  obtain ⟨c, rfl⟩ := ha
  refine ⟨-c, ?_⟩
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [hurwitzEmbed] <;> ring`
  ext <;> simp <;> ring

theorem isHurwitz_sub {a b : Q} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a - b) := by
  simpa only [sub_eq_add_neg] using isHurwitz_add ha (isHurwitz_neg hb)

theorem isHurwitz_star {a : Q} (ha : IsHurwitz a) : IsHurwitz (star a) := by
  obtain ⟨c, rfl⟩ := ha
  refine ⟨![c 0 + c 3, -c 1, -c 2, -c 3], ?_⟩
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [hurwitzEmbed] <;> ring`
  ext <;> simp <;> ring

def hurwitzMul (c d : IVec) : IVec :=
  ![d 0*c 0 - d 1*c 1 + d 1*c 2 - d 2*c 3 - d 2*c 1 - d 2*c 2 - d 3*c 3 - d 3*c 1,
    d 0*c 1 + d 1*c 3 + d 1*c 0 + d 1*c 2 - d 2*c 3 - d 2*c 1 + d 3*c 2,
    d 0*c 2 + d 1*c 3 + d 1*c 2 + d 2*c 0 - d 2*c 1 - d 3*c 1 + d 3*c 2,
    d 0*c 3 - d 1*c 3 - 2*d 1*c 2 + d 2*c 3 + 2*d 2*c 1 + d 3*c 3 +
      d 3*c 0 + d 3*c 1 - d 3*c 2]

theorem hurwitzEmbed_mul (c d : IVec) :
    hurwitzEmbed (hurwitzMul c d) = hurwitzEmbed c * hurwitzEmbed d := by
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [hurwitzEmbed, hurwitzMul] <;> ring`
  ext <;> simp [hurwitzMul] <;> ring

theorem isHurwitz_mul {a b : Q} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a * b) := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  exact ⟨hurwitzMul c d, hurwitzEmbed_mul c d⟩

theorem normSq_hurwitzEmbed (c : IVec) :
    Quaternion.normSq (hurwitzEmbed c) = (normForm c : ℚ) := by
  -- PORT: the projection lemmas above, not the definition; was `simp [Quaternion.normSq_def', hurwitzEmbed, normForm]`
  simp [Quaternion.normSq_def', normForm]
  ring

theorem normForm_nonneg (c : IVec) : 0 ≤ normForm c := by
  have h := Quaternion.normSq_nonneg (a := hurwitzEmbed c)
  rw [normSq_hurwitzEmbed] at h
  exact_mod_cast h

theorem isHurwitz_normSq_integer {a : Q} (ha : IsHurwitz a) :
    ∃ n : ℤ, 0 ≤ n ∧ Quaternion.normSq a = (n : ℚ) := by
  obtain ⟨c, rfl⟩ := ha
  exact ⟨normForm c, normForm_nonneg c, normSq_hurwitzEmbed c⟩

theorem isHurwitz_iff_integer_or_half (q : Q) :
    IsHurwitz q ↔ (∃ v : IVec, integerQ v = q) ∨ (∃ v : IVec, halfQ v = q) := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c 3 = 2 * (c 3 / 2) ∨ c 3 = 2 * (c 3 / 2) + 1 := by omega
    rcases hc with hc | hc
    · left
      refine ⟨![c 0 + c 3 / 2, c 1 + c 3 / 2, c 2 + c 3 / 2, c 3 / 2], ?_⟩
      have hq : (c 3 : ℚ) = 2 * ((c 3 / 2 : ℤ) : ℚ) := by exact_mod_cast hc
      ext <;> simp [integerQ, hurwitzEmbed, hq]
    · right
      refine ⟨![c 0 + c 3 / 2, c 1 + c 3 / 2, c 2 + c 3 / 2, c 3 / 2], ?_⟩
      have hq : (c 3 : ℚ) = 2 * ((c 3 / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast hc
      ext <;> simp [halfQ, hurwitzEmbed, hq] <;> ring
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact integerQ_isHurwitz v
    · exact halfQ_isHurwitz v

def integerMul (v w : IVec) : IVec :=
  ![v 0*w 0 - v 1*w 1 - v 2*w 2 - v 3*w 3,
    v 0*w 1 + v 1*w 0 + v 2*w 3 - v 3*w 2,
    v 0*w 2 - v 1*w 3 + v 2*w 0 + v 3*w 1,
    v 0*w 3 + v 1*w 2 - v 2*w 1 + v 3*w 0]

def integerStar (v : IVec) : IVec := ![v 0, -v 1, -v 2, -v 3]

theorem integerQ_add (v w : IVec) : integerQ (v + w) = integerQ v + integerQ w := by
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [integerQ]`
  ext <;> simp

theorem integerQ_mul (v w : IVec) : integerQ (integerMul v w) = integerQ v * integerQ w := by
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [integerQ, integerMul]`
  ext <;> simp [integerMul]

theorem integerQ_star (v : IVec) : integerQ (integerStar v) = star (integerQ v) := by
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [integerQ, integerStar]`
  ext <;> simp [integerStar]

theorem odd_coordinate_decomposition (v : ℤ) :
    ∃ r s : ℤ, (r = 1 ∨ r = -1) ∧ 2 * v + 1 = r + 4 * s := by
  by_cases hv : v % 2 = 0
  · exact ⟨1, v / 2, Or.inl rfl, by omega⟩
  · exact ⟨-1, (v + 1) / 2, Or.inr rfl, by omega⟩

def halfSignQ (r : IVec) : Q := (1 / 2 : ℚ) • integerQ r

theorem halfSignQ_isHurwitz (r : IVec) (hr : ∀ i, r i = 1 ∨ r i = -1) :
    IsHurwitz (halfSignQ r) := by
  have h : ∀ i, (1 / 2 : ℚ) * (r i : ℚ) = (((r i - 1) / 2 : ℤ) : ℚ) + 1 / 2 := by
    intro i
    rcases hr i with hi | hi <;> norm_num [hi]
  have he : halfSignQ r = halfQ (fun i => (r i - 1) / 2) := by
    ext
    exacts [h 0, h 1, h 2, h 3]
  rw [he]
  exact halfQ_isHurwitz _

theorem normSq_halfSignQ (r : IVec) (hr : ∀ i, r i = 1 ∨ r i = -1) :
    Quaternion.normSq (halfSignQ r) = 1 := by
  have h : ∀ i, (r i : ℚ) ^ 2 = 1 := by
    intro i
    rcases hr i with hi | hi <;> simp [hi]
  rw [halfSignQ, Quaternion.normSq_smul]
  -- PORT: the projection lemmas above, not the definition; was `simp [Quaternion.normSq_def', integerQ, h]`
  simp [Quaternion.normSq_def', h]
  norm_num

theorem halfQ_decomposition (v : IVec) :
    ∃ r s : IVec, (∀ i, r i = 1 ∨ r i = -1) ∧
      halfQ v = halfSignQ r + (2 : ℚ) • integerQ s := by
  choose r s hrs hvs using fun i => odd_coordinate_decomposition (v i)
  refine ⟨r, s, hrs, ?_⟩
  have h : ∀ i, (v i : ℚ) + 1 / 2 = (1 / 2 : ℚ) * (r i : ℚ) + 2 * (s i : ℚ) := by
    intro i
    have hi : 2 * (v i : ℚ) + 1 = (r i : ℚ) + 4 * (s i : ℚ) := by exact_mod_cast hvs i
    linarith
  ext
  exacts [h 0, h 1, h 2, h 3]

theorem double_mul_star_halfSignQ (r s : IVec) :
    ((2 : ℚ) • integerQ s) * star (halfSignQ r) = integerQ s * star (integerQ r) := by
  -- PORT: the projection lemmas above, not the definition; was `ext <;> simp [halfSignQ, integerQ]`
  ext <;> simp [halfSignQ]

theorem right_integral_associate {q : Q} (hq : IsHurwitz q) :
    ∃ u : Q, ∃ v : IVec, IsHurwitz u ∧ Quaternion.normSq u = 1 ∧ q * u = integerQ v := by
  rcases (isHurwitz_iff_integer_or_half q).mp hq with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨1, v, isHurwitz_one, by simp, by simp⟩
  · obtain ⟨r, s, hr, he⟩ := halfQ_decomposition v
    refine ⟨star (halfSignQ r), ![1, 0, 0, 0] + integerMul s (integerStar r),
      isHurwitz_star (halfSignQ_isHurwitz r hr), ?_, ?_⟩
    · simpa using normSq_halfSignQ r hr
    · rw [he, add_mul, Quaternion.self_mul_star, normSq_halfSignQ r hr,
        double_mul_star_halfSignQ, integerQ_add, integerQ_mul, integerQ_star]
      congr 1

theorem right_integral_unit_associate {q : Q} (hq : IsHurwitz q) :
    ∃ u : Q, ∃ v : IVec,
      IsHurwitz u ∧ IsHurwitz (star u) ∧ Quaternion.normSq u = 1 ∧
      u * star u = 1 ∧ star u * u = 1 ∧ q * u = integerQ v ∧
      integerQ v * star u = q ∧ Quaternion.normSq (integerQ v) = Quaternion.normSq q := by
  obtain ⟨u, v, hu, hn, hv⟩ := right_integral_associate hq
  have hu1 : u * star u = 1 := by rw [Quaternion.self_mul_star, hn]; rfl
  have hu2 : star u * u = 1 := by rw [Quaternion.star_mul_self, hn]; rfl
  refine ⟨u, v, hu, isHurwitz_star hu, hn, hu1, hu2, hv, ?_, ?_⟩
  · rw [← hv, mul_assoc, hu1, mul_one]
  · rw [← hv, map_mul, hn, mul_one]

end DesertOctavian.V172
