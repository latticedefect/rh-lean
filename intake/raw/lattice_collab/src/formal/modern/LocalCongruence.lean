import LatticeIntegral

namespace DesertOctavian

/-- The integer quartic form already used in `latticeFieldInteger`. -/
def fieldIntegerForm (N Q C E : ℤ) : ℤ :=
  (3 * N ^ 2 + Q ^ 2 + 2 * Q * E - 2 * E ^ 2 - C ^ 2) ^ 2 -
    2 * (3 * N * Q - C * (Q - 2 * E)) ^ 2

private theorem norm_four (a b : ℤ) (h : 4 ∣ a ^ 2 - 2 * b ^ 2) :
    2 ∣ a ∧ 2 ∣ b := by
  have hm := Int.emod_eq_zero_of_dvd h
  have ha := Int.emod_nonneg a (by norm_num : (4 : ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by norm_num : (4 : ℤ) ≠ 0)
  have ha' := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 4)
  have hb' := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 4)
  rw [Int.sub_emod, pow_two, pow_two, Int.mul_emod a a,
    Int.mul_emod 2 (b * b), Int.mul_emod b b] at hm
  interval_cases ha4 : a % 4 <;> interval_cases hb4 : b % 4 <;>
    norm_num [ha4, hb4] at hm <;> omega

private theorem norm_three (a b : ℤ) (h : 3 ∣ a ^ 2 - 2 * b ^ 2) :
    3 ∣ a ∧ 3 ∣ b := by
  have hm := Int.emod_eq_zero_of_dvd h
  have ha := Int.emod_nonneg a (by norm_num : (3 : ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by norm_num : (3 : ℤ) ≠ 0)
  have ha' := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 3)
  have hb' := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 3)
  rw [Int.sub_emod, pow_two, pow_two, Int.mul_emod a a,
    Int.mul_emod 2 (b * b), Int.mul_emod b b] at hm
  interval_cases ha3 : a % 3 <;> interval_cases hb3 : b % 3 <;>
    norm_num [ha3, hb3] at hm
  all_goals omega

private theorem norm_sixteen (a b : ℤ) (h : 16 ∣ a ^ 2 - 2 * b ^ 2) :
    4 ∣ a ∧ 4 ∣ b := by
  obtain ⟨ha, hb⟩ := norm_four a b (dvd_trans (by norm_num) h)
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have h' : 4 ∣ a' ^ 2 - 2 * b' ^ 2 := by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    nlinarith [hk]
  obtain ⟨ha', hb'⟩ := norm_four a' b' h'
  constructor <;> omega

private theorem norm_eightyone (a b : ℤ) (h : 81 ∣ a ^ 2 - 2 * b ^ 2) :
    9 ∣ a ∧ 9 ∣ b := by
  obtain ⟨ha, hb⟩ := norm_three a b (dvd_trans (by norm_num) h)
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have h' : 3 ∣ a' ^ 2 - 2 * b' ^ 2 := by
    obtain ⟨k, hk⟩ := h
    refine ⟨3 * k, ?_⟩
    nlinarith [hk]
  obtain ⟨ha', hb'⟩ := norm_three a' b' h'
  constructor <;> omega

private theorem quadratic_two (N Q C E : ℤ) (hN : 2 ∣ N)
    (hA : 4 ∣ 3 * N ^ 2 + Q ^ 2 + 2 * Q * E - 2 * E ^ 2 - C ^ 2)
    (hB : 4 ∣ 3 * N * Q - C * (Q - 2 * E)) :
    2 ∣ Q ∧ 2 ∣ C ∧ 2 ∣ E := by
  obtain ⟨n, rfl⟩ := hN
  have hq : Q = 2 * (Q / 2) ∨ Q = 2 * (Q / 2) + 1 := by omega
  have hc : C = 2 * (C / 2) ∨ C = 2 * (C / 2) + 1 := by omega
  have he : E = 2 * (E / 2) ∨ E = 2 * (E / 2) + 1 := by omega
  rcases hq with hq | hq <;> rcases hc with hc | hc <;> rcases he with he | he <;>
    rw [hq, hc, he] at hA hB <;> ring_nf at hA hB <;> omega

private theorem quadratic_three (N Q C E : ℤ) (hN : 3 ∣ N)
    (hA : 9 ∣ 3 * N ^ 2 + Q ^ 2 + 2 * Q * E - 2 * E ^ 2 - C ^ 2)
    (hB : 9 ∣ 3 * N * Q - C * (Q - 2 * E)) :
    3 ∣ Q ∧ 3 ∣ C ∧ 3 ∣ E := by
  obtain ⟨n, rfl⟩ := hN
  have hq : Q = 3 * (Q / 3) ∨ Q = 3 * (Q / 3) + 1 ∨ Q = 3 * (Q / 3) + 2 := by omega
  have hc : C = 3 * (C / 3) ∨ C = 3 * (C / 3) + 1 ∨ C = 3 * (C / 3) + 2 := by omega
  have he : E = 3 * (E / 3) ∨ E = 3 * (E / 3) + 1 ∨ E = 3 * (E / 3) + 2 := by omega
  rcases hq with hq | hq | hq <;> rcases hc with hc | hc | hc <;>
    rcases he with he | he | he <;>
    rw [hq, hc, he] at hA hB <;> ring_nf at hA hB <;> omega

/-- At even N, divisibility by 16 is exactly evenness of the other three coordinates. -/
theorem fieldIntegerForm_dvd_sixteen (N Q C E : ℤ) (hN : 2 ∣ N) :
    16 ∣ fieldIntegerForm N Q C E ↔ 2 ∣ Q ∧ 2 ∣ C ∧ 2 ∣ E := by
  constructor
  · intro h
    obtain ⟨hA, hB⟩ := norm_sixteen
      (3 * N ^ 2 + Q ^ 2 + 2 * Q * E - 2 * E ^ 2 - C ^ 2)
      (3 * N * Q - C * (Q - 2 * E)) h
    exact quadratic_two N Q C E hN hA hB
  · rintro ⟨hQ, hC, hE⟩
    obtain ⟨n, rfl⟩ := hN
    obtain ⟨q, rfl⟩ := hQ
    obtain ⟨c, rfl⟩ := hC
    obtain ⟨e, rfl⟩ := hE
    refine ⟨fieldIntegerForm n q c e, ?_⟩
    unfold fieldIntegerForm
    ring

/-- At N divisible by 3, divisibility by 81 is exactly divisibility of Q,C,E by 3. -/
theorem fieldIntegerForm_dvd_eightyone (N Q C E : ℤ) (hN : 3 ∣ N) :
    81 ∣ fieldIntegerForm N Q C E ↔ 3 ∣ Q ∧ 3 ∣ C ∧ 3 ∣ E := by
  constructor
  · intro h
    obtain ⟨hA, hB⟩ := norm_eightyone
      (3 * N ^ 2 + Q ^ 2 + 2 * Q * E - 2 * E ^ 2 - C ^ 2)
      (3 * N * Q - C * (Q - 2 * E)) h
    exact quadratic_three N Q C E hN hA hB
  · rintro ⟨hQ, hC, hE⟩
    obtain ⟨n, rfl⟩ := hN
    obtain ⟨q, rfl⟩ := hQ
    obtain ⟨c, rfl⟩ := hC
    obtain ⟨e, rfl⟩ := hE
    refine ⟨fieldIntegerForm n q c e, ?_⟩
    unfold fieldIntegerForm
    ring

/-- The simultaneous 2- and 3-primary criterion. -/
theorem fieldIntegerForm_dvd_1296 (N Q C E : ℤ) (hN : 6 ∣ N) :
    1296 ∣ fieldIntegerForm N Q C E ↔ 6 ∣ Q ∧ 6 ∣ C ∧ 6 ∣ E := by
  have h2 := fieldIntegerForm_dvd_sixteen N Q C E (by omega)
  have h3 := fieldIntegerForm_dvd_eightyone N Q C E (by omega)
  omega

/-- Specialization to the original physical lattice coordinate forms from V123. -/
theorem latticeFieldInteger_dvd_sixteen (c : VecZ) (hN : 2 ∣ latticeN c) :
    16 ∣ latticeFieldInteger c ↔
      2 ∣ latticeQ c ∧ 2 ∣ latticeC c ∧ 2 ∣ latticeE c :=
  fieldIntegerForm_dvd_sixteen (latticeN c) (latticeQ c) (latticeC c) (latticeE c) hN

/-- Specialization to the original physical lattice coordinate forms from V123. -/
theorem latticeFieldInteger_dvd_eightyone (c : VecZ) (hN : 3 ∣ latticeN c) :
    81 ∣ latticeFieldInteger c ↔
      3 ∣ latticeQ c ∧ 3 ∣ latticeC c ∧ 3 ∣ latticeE c :=
  fieldIntegerForm_dvd_eightyone (latticeN c) (latticeQ c) (latticeC c) (latticeE c) hN

/-- Combined specialization; this does not classify the admissible shell factors. -/
theorem latticeFieldInteger_dvd_1296 (c : VecZ) (hN : 6 ∣ latticeN c) :
    1296 ∣ latticeFieldInteger c ↔
      6 ∣ latticeQ c ∧ 6 ∣ latticeC c ∧ 6 ∣ latticeE c :=
  fieldIntegerForm_dvd_1296 (latticeN c) (latticeQ c) (latticeC c) (latticeE c) hN

end DesertOctavian
