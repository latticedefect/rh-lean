import HurwitzResidue
import HurwitzPrincipal
import NormLift

namespace DesertOctavian.V173
open DesertOctavian.V172

/-- Actual Hurwitz elements whose residue columns lie on the line `(1,t)`. -/
def labelIdeal (m : ℕ) (A B t : ZMod m) : Set Q :=
  {q | IsHurwitz q ∧
    (residueMatrix m A B q) 1 0 = t * (residueMatrix m A B q) 0 0 ∧
    (residueMatrix m A B q) 1 1 = t * (residueMatrix m A B q) 0 1}

def labelMatrix {m : ℕ} (t : ZMod m) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
  !![1, 0; t, 0]

theorem labelIdeal_right {m : ℕ} (hm : Odd m) {A B : ZMod m}
    (hAB : A ^ 2 + B ^ 2 = -1) (t : ZMod m) :
    IsHurwitzRightIdeal (labelIdeal m A B t) := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · have hz := residueMatrix_intCast (A := A) (B := B) hm 0
    simp only [Int.cast_zero] at hz
    exact ⟨isHurwitz_zero, by simp [hz], by simp [hz]⟩
  · intro x hx y hy
    refine ⟨isHurwitz_sub hx.1 hy.1, ?_, ?_⟩
    all_goals
      rw [residueMatrix_sub hx.1 hy.1]
      simp only [Matrix.sub_apply]
    · rw [hx.2.1, hy.2.1]; ring
    · rw [hx.2.2, hy.2.2]; ring
  · intro x hx q hq
    refine ⟨isHurwitz_mul hx.1 hq, ?_, ?_⟩
    all_goals
      rw [residueMatrix_mul hm hAB hx.1 hq]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hx.2.1, hx.2.2]
      ring

theorem scalar_mem_labelIdeal {m : ℕ} (hm : Odd m) (A B t : ZMod m) :
    (m : Q) ∈ labelIdeal m A B t := by
  have hh : IsHurwitz (m : Q) := by
    exact_mod_cast normLift_scalar_isHurwitz (m : ℤ)
  have hz : residueMatrix m A B (m : Q) = 0 := by
    rw [residueMatrix_natCast hm]
    simp
  exact ⟨hh, by simp [hz], by simp [hz]⟩

theorem labelIdeal_nonzero {m : ℕ} (hm : 0 < m) (ho : Odd m) (A B t : ZMod m) :
    ∃ q ∈ labelIdeal m A B t, q ≠ 0 := by
  refine ⟨m, scalar_mem_labelIdeal ho A B t, ?_⟩
  intro he
  have hre := congrArg (fun q : Q => q.re) he
  have hm0 : (m : ℚ) = 0 := by simpa using hre
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) hm0

theorem labelIdeal_norm_dvd {m : ℕ} (ho : Odd m) {A B t : ZMod m}
    (hAB : A ^ 2 + B ^ 2 = -1) {q : Q} (hq : q ∈ labelIdeal m A B t)
    (n : ℤ) (hn : Quaternion.normSq q = (n : ℚ)) : (m : ℤ) ∣ n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mp
  rw [← residueMatrix_det ho hAB hq.1 n hn, Matrix.det_fin_two]
  rw [hq.2.1, hq.2.2]
  ring

/-- Every residue label has an integral lift whose scalar trace is one. -/
theorem exists_integral_label_lift {m : ℕ} (ho : Odd m) {A B : ZMod m}
    (hAB : A ^ 2 + B ^ 2 = -1) (t : ZMod m) :
    ∃ v : IVec, residueMatrix m A B (integerQ v) = labelMatrix t ∧
      (2 * v 0 : ZMod m) = 1 := by
  let h := halfMod m
  let w : Fin 4 → ZMod m := ![h, -t * h, (-A - B * t) * h, (A * t - B) * h]
  choose v hv using fun i : Fin 4 => ZMod.intCast_surjective (w i)
  have htwo : (2 : ZMod m) * h = 1 := two_mul_halfMod ho
  refine ⟨v, ?_, ?_⟩
  · rw [residueMatrix_integerQ ho]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [labelMatrix, hv, w]
    · linear_combination -h * hAB + htwo
    · linear_combination -t * h * hAB
    · linear_combination -t * h * hAB + t * htwo
    · linear_combination h * hAB
  · simpa [hv, w] using htwo

theorem label_lift_mem {m : ℕ} {A B t : ZMod m} {q : Q} (hq : IsHurwitz q)
    (hM : residueMatrix m A B q = labelMatrix t) : q ∈ labelIdeal m A B t := by
  exact ⟨hq, by simp [hM, labelMatrix], by simp [hM, labelMatrix]⟩

theorem label_lift_separates {m : ℕ} {A B t s : ZMod m} {q : Q}
    (hM : residueMatrix m A B q = labelMatrix t) (hq : q ∈ labelIdeal m A B s) :
    t = s := by
  have h := hq.2.1
  simpa [hM, labelMatrix] using h

/-- The corrected actual element retains its full label and has norm `m mod m²`. -/
theorem exists_corrected_label_lift {m : ℕ} (ho : Odd m) {A B : ZMod m}
    (hAB : A ^ 2 + B ^ 2 = -1) (t : ZMod m) :
    ∃ q : Q, IsHurwitz q ∧ residueMatrix m A B q = labelMatrix t ∧
      ∃ z : ℤ, Quaternion.normSq q = (z : ℚ) ∧ (m : ℤ) ^ 2 ∣ z - m := by
  obtain ⟨v, hM, ht⟩ := exists_integral_label_lift ho hAB t
  have hv := integerQ_isHurwitz v
  have hI := label_lift_mem hv hM
  obtain ⟨c, hc⟩ := labelIdeal_norm_dvd ho hAB hI (∑ i, v i ^ 2) (integerQ_normSq v)
  have hn : Quaternion.normSq (integerQ v) = (m : ℚ) * c := by
    rw [integerQ_normSq, hc]
    push_cast
    rfl
  have htrdiv : (m : ℤ) ∣ 2 * v 0 - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    rw [ht]
    ring
  obtain ⟨k, hk⟩ := htrdiv
  have htr : 2 * (integerQ v).re = 1 + (m : ℚ) * k := by
    have hh : 2 * (v 0 : ℚ) - 1 = (m : ℚ) * k := by exact_mod_cast hk
    change 2 * (v 0 : ℚ) = _
    linarith
  refine ⟨normLift (integerQ v) m c, normLift_isHurwitz hv m c, ?_, ?_⟩
  · obtain ⟨u, hu, he⟩ := normLift_same_residue (integerQ v) m c
    rw [he, residueMatrix_add hv (isHurwitz_mul (normLift_scalar_isHurwitz m) hu),
      residueMatrix_mul ho hAB (normLift_scalar_isHurwitz m) hu,
      residueMatrix_intCast ho]
    simpa using hM
  · exact normLift_integer_norm (integerQ v) m c k hn htr

end DesertOctavian.V173
