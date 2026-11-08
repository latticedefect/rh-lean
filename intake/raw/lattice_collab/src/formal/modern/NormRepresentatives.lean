import LabelIdeals
import OddModSplit

namespace DesertOctavian.V173
open DesertOctavian.V172

theorem norm_dvd_of_right_multiple {a b q : Q} (hq : IsHurwitz q)
    {d z : ℤ} (hb : Quaternion.normSq b = (d : ℚ))
    (ha : Quaternion.normSq a = (z : ℚ)) (he : a = b * q) : d ∣ z := by
  obtain ⟨n, _hn0, hn⟩ := isHurwitz_normSq_integer hq
  refine ⟨n, ?_⟩
  have hh : (z : ℚ) = (d : ℚ) * n := by rw [← ha, he, map_mul, hb, hn]
  exact_mod_cast hh

/-- Each actual residue-line ideal has an integral generator of exactly the
modulus norm. No representation count or norm-level realization is assumed. -/
theorem exists_label_norm_generator {m : ℕ} (hm : 0 < m) (ho : Odd m)
    {A B : ZMod m} (hAB : A ^ 2 + B ^ 2 = -1) (t : ZMod m) :
    ∃ v : IVec, (∑ i, v i ^ 2) = (m : ℤ) ∧ integerQ v ∈ labelIdeal m A B t ∧
      ∀ x : Q, x ∈ labelIdeal m A B t ↔
        ∃ q : Q, IsHurwitz q ∧ x = integerQ v * q := by
  obtain ⟨v, hvI, hv0, _hmin, hgen⟩ := hurwitz_right_ideal_integer_generator
    (labelIdeal m A B t) (labelIdeal_right ho hAB t) (labelIdeal_nonzero hm ho A B t)
  let d : ℤ := ∑ i, v i ^ 2
  have hdn : Quaternion.normSq (integerQ v) = (d : ℚ) := integerQ_normSq v
  have hdpos : 0 < d := by
    have hp : 0 < Quaternion.normSq (integerQ v) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hv0))
    rw [hdn] at hp
    exact_mod_cast hp
  have hmd : (m : ℤ) ∣ d := labelIdeal_norm_dvd ho hAB hvI d hdn
  obtain ⟨u, hu, hmu⟩ := (hgen m).mp (scalar_mem_labelIdeal ho A B t)
  have hmn : Quaternion.normSq (m : Q) = (((m : ℤ) ^ 2 : ℤ) : ℚ) := by
    simp [Quaternion.normSq_natCast]
  have hdm : d ∣ (m : ℤ) ^ 2 := norm_dvd_of_right_multiple hu hdn hmn hmu
  obtain ⟨a, ha, hMa, z, hz, hzm⟩ := exists_corrected_label_lift ho hAB t
  obtain ⟨w, hw, haw⟩ := (hgen a).mp (label_lift_mem ha hMa)
  have hdz : d ∣ z := norm_dvd_of_right_multiple hw hdn hz haw
  have heq : d = (m : ℤ) := norm_level_saturation m d z
    (by exact_mod_cast hm) hdpos hmd hdm hdz hzm
  exact ⟨v, heq, hvI, hgen⟩

/-- Complete ordered signed integer four-square carrier, with no quotient. -/
def FourSquareLevel (m : ℕ) := {v : IVec // (∑ i, v i ^ 2) = (m : ℤ)}

/-- Residue labels inject into actual integer norm-m outputs for every positive
odd modulus, including prime powers and composites. -/
theorem exists_injective_fourSquare_labels (m : ℕ) (hm : 0 < m) (ho : Odd m) :
    ∃ f : ZMod m → FourSquareLevel m, Function.Injective f := by
  classical
  obtain ⟨A, B, hAB⟩ := exists_sq_add_sq_eq_neg_one m hm ho
  choose v hnorm hmem hgen using exists_label_norm_generator hm ho hAB
  let f : ZMod m → FourSquareLevel m := fun t => ⟨v t, hnorm t⟩
  refine ⟨f, ?_⟩
  intro t s he
  have hv : v t = v s := congrArg Subtype.val he
  obtain ⟨a, ha, hMa, _z, _hz, _hzm⟩ := exists_corrected_label_lift ho hAB t
  obtain ⟨q, hq, heq⟩ := (hgen t a).mp (label_lift_mem ha hMa)
  have haI : a ∈ labelIdeal m A B s := by
    apply (hgen s a).mpr
    exact ⟨q, hq, by simpa [hv] using heq⟩
  exact label_lift_separates hMa haI

theorem integer_le_square (x : ℤ) : x ≤ x ^ 2 := by
  by_cases hx : x ≤ 0
  · nlinarith [sq_nonneg x]
  · have hx1 : 1 ≤ x := by omega
    nlinarith [mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x - 1)]

theorem fourSquare_coordinate_bound {m : ℕ} (v : FourSquareLevel m) (i : Fin 4) :
    -(m : ℤ) ≤ v.val i ∧ v.val i ≤ (m : ℤ) := by
  have hsq : v.val i ^ 2 ≤ (m : ℤ) := by
    calc
      _ ≤ ∑ j : Fin 4, v.val j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v.val j)) (Finset.mem_univ i)
      _ = _ := v.property
  constructor
  · have hh := integer_le_square (-v.val i)
    nlinarith
  · exact (integer_le_square _).trans hsq

instance fourSquareLevel_finite (m : ℕ) : Finite (FourSquareLevel m) := by
  let f : FourSquareLevel m → (Fin 4 → Set.Icc (-(m : ℤ)) (m : ℤ)) :=
    fun v i => ⟨v.val i, fourSquare_coordinate_bound v i⟩
  apply Finite.of_injective f
  intro v w h
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun h i)

noncomputable def fourSquareCount (m : ℕ) : ℕ := Nat.card (FourSquareLevel m)

/-- Universal lower count on the complete ordered signed four-square carrier. -/
theorem odd_le_fourSquareCount (m : ℕ) (hm : 0 < m) (ho : Odd m) :
    m ≤ fourSquareCount m := by
  obtain ⟨f, hf⟩ := exists_injective_fourSquare_labels m hm ho
  have hc := Nat.card_le_card_of_injective f hf
  simpa [fourSquareCount] using hc

end DesertOctavian.V173
