import V304Definitions

/-! Finite elementary sieve for the literal V304 even-squarefree set.
Source candidate only: compilation and full-unit acceptance are owned by root. -/
noncomputable section
open Finset
namespace DesertTargetAudit.V304

private def oddUpTo (R : ℕ) : Finset ℕ := (Icc 1 R).filter Odd

private def oddSquarefreeUpTo (R : ℕ) : Finset ℕ :=
  (oddUpTo R).filter Squarefree

private def oddBadUpTo (R : ℕ) : Finset ℕ :=
  (oddUpTo R).filter (fun r => ¬ Squarefree r)

private def squareMultiples (R d : ℕ) : Finset ℕ :=
  (Icc 1 (R / (d * d))).image (fun k => d * d * k)

private lemma odd_count (R : ℕ) :
    (R : ℝ) / 2 ≤ ((oddUpTo R).card : ℝ) := by
  classical
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  have hsub : (range ((R + 1) / 2)).image (fun k => 2 * k + 1) ⊆ oddUpTo R := by
    intro r hr
    rcases mem_image.mp hr with ⟨k, hk, rfl⟩
    have hk' := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  have hcard : (R + 1) / 2 ≤ (oddUpTo R).card := by
    simpa only [card_image_of_injective _ hinj, card_range] using card_le_card hsub
  have hhalf : R ≤ 2 * ((R + 1) / 2) := by omega
  have hhalf' : (R : ℝ) ≤ 2 * (((R + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hhalf
  have hcard' : (((R + 1) / 2 : ℕ) : ℝ) ≤ ((oddUpTo R).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma finite_inverse_square_tail_aux (n : ℕ) :
    (∑ d ∈ Icc 3 (n + 3), (1 : ℝ) / (d : ℝ)^2) ≤
      4 / 9 - 1 / (n + 3 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hi : Icc 3 (n + 1 + 3) = insert (n + 4) (Icc 3 (n + 3)) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    have hn : (n + 4) ∉ Icc 3 (n + 3) := by simp
    have ha : (0 : ℝ) < n + 3 := by positivity
    have hb : (0 : ℝ) < n + 4 := by positivity
    have hstep : (1 : ℝ) / (n + 4 : ℝ)^2 ≤
        1 / (n + 3 : ℝ) - 1 / (n + 4 : ℝ) := by
      apply (div_le_iff₀ (sq_pos_of_pos hb)).mpr
      have hid : (1 / (n + 3 : ℝ) - 1 / (n + 4 : ℝ)) * (n + 4 : ℝ)^2 =
          (n + 4 : ℝ) / (n + 3 : ℝ) := by
        field_simp
        ring
      rw [hid]
      exact (le_div_iff₀ ha).mpr (by linarith)
    rw [show n + 1 + 3 = n + 4 by omega] at hi
    rw [show n.succ + 3 = n + 4 by omega, hi, sum_insert hn]
    push_cast
    push_cast at ih
    rw [show (n : ℝ) + 1 + 3 = n + 4 by ring]
    linarith

private lemma finite_inverse_square_tail (R : ℕ) :
    (∑ d ∈ Icc 3 R, (1 : ℝ) / (d : ℝ)^2) ≤ 4 / 9 := by
  by_cases hR : 3 ≤ R
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hR
    have h := finite_inverse_square_tail_aux n
    have hn : (0 : ℝ) ≤ 1 / (n + 3 : ℝ) := by positivity
    simpa [Nat.add_comm] using le_trans h (by linarith)
  · have he : Icc 3 R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have := mem_Icc.mp hd
      omega
    norm_num [he]

private lemma odd_bad_cover (R : ℕ) :
    oddBadUpTo R ⊆ (Icc 3 R).biUnion (squareMultiples R) := by
  classical
  intro r hr
  rcases mem_filter.mp hr with ⟨hor, hsq⟩
  rcases mem_filter.mp hor with ⟨hrr, hodd⟩
  rcases mem_Icc.mp hrr with ⟨hr1, hrR⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have hd : 2 ∣ r := dvd_trans (by norm_num : 2 ∣ 2 * 2) hpp
    obtain ⟨k, hk⟩ := hd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨k, by omega⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hppR : p * p ≤ R := (Nat.le_of_dvd (by omega : 0 < r) hpp).trans hrR
  have hpR : p ≤ R := by nlinarith
  obtain ⟨k, hk⟩ := hpp
  have hk1 : 1 ≤ k := by
    by_contra hh
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkR : k ≤ R / (p * p) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < p * p)).mpr
    nlinarith [hrR]
  apply mem_biUnion.mpr
  refine ⟨p, mem_Icc.mpr ⟨hp3, hpR⟩, ?_⟩
  exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hkR⟩, hk.symm⟩

private lemma squareMultiples_count (R d : ℕ) (hd : 3 ≤ d) :
    ((squareMultiples R d).card : ℝ) ≤ (R : ℝ) / (d : ℝ)^2 := by
  classical
  have hc : (squareMultiples R d).card ≤ R / (d * d) := by
    simpa [squareMultiples, Nat.card_Icc] using
      (card_image_le (s := Icc 1 (R / (d * d))) (f := fun k => d * d * k))
  have hm : (R / (d * d)) * (d * d) ≤ R := Nat.div_mul_le_self _ _
  have hm' : ((R / (d * d) : ℕ) : ℝ) * ((d : ℝ) * d) ≤ R := by
    exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc' : ((squareMultiples R d).card : ℝ) ≤ ((R / (d * d) : ℕ) : ℝ) := by
    exact_mod_cast hc
  apply hc'.trans
  apply (le_div_iff₀ (sq_pos_of_pos hd')).mpr
  simpa [pow_two] using hm'

private lemma odd_bad_count (R : ℕ) :
    ((oddBadUpTo R).card : ℝ) ≤ 4 * R / 9 := by
  classical
  have hc : (oddBadUpTo R).card ≤ ∑ d ∈ Icc 3 R, (squareMultiples R d).card :=
    (card_le_card (odd_bad_cover R)).trans card_biUnion_le
  have hc' : ((oddBadUpTo R).card : ℝ) ≤
      ∑ d ∈ Icc 3 R, ((squareMultiples R d).card : ℝ) := by exact_mod_cast hc
  calc
    ((oddBadUpTo R).card : ℝ) ≤
        ∑ d ∈ Icc 3 R, ((squareMultiples R d).card : ℝ) := hc'
    _ ≤ ∑ d ∈ Icc 3 R, (R : ℝ) / (d : ℝ)^2 := by
      exact sum_le_sum fun d hd => squareMultiples_count R d (mem_Icc.mp hd).1
    _ = (R : ℝ) * ∑ d ∈ Icc 3 R, (1 : ℝ) / (d : ℝ)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ (R : ℝ) * (4 / 9) :=
      mul_le_mul_of_nonneg_left (finite_inverse_square_tail R) (Nat.cast_nonneg _)
    _ = 4 * R / 9 := by ring

private lemma odd_squarefree_count (R : ℕ) :
    (R : ℝ) / 18 ≤ ((oddSquarefreeUpTo R).card : ℝ) := by
  classical
  have hc : (oddSquarefreeUpTo R).card + (oddBadUpTo R).card = (oddUpTo R).card :=
    card_filter_add_card_filter_not Squarefree
  have hc' : ((oddSquarefreeUpTo R).card : ℝ) + ((oddBadUpTo R).card : ℝ) =
      ((oddUpTo R).card : ℝ) := by exact_mod_cast hc
  have ho := odd_count R
  have hb := odd_bad_count R
  linarith

private lemma double_odd_squarefree_mem {M r : ℕ}
    (hr : r ∈ oddSquarefreeUpTo (M / 2)) : 2 * r ∈ evenSquarefree M := by
  classical
  rcases mem_filter.mp hr with ⟨hor, hsq⟩
  rcases mem_filter.mp hor with ⟨hrr, hodd⟩
  rcases mem_Icc.mp hrr with ⟨hr1, hrM⟩
  have hm : r * 2 ≤ M := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hrM
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨?_, ?_⟩⟩
  · exact ⟨r, by omega⟩
  · exact (Nat.squarefree_mul hodd.coprime_two_left).mpr ⟨Nat.squarefree_two, hsq⟩

/-- A finite elementary sieve, valid from the first nonempty even endpoint. -/
theorem evenSquarefree_card_lower (M : ℕ) (hM : 2 ≤ M) :
    (M : ℝ) / 54 ≤ ((evenSquarefree M).card : ℝ) := by
  classical
  have hinj : Function.Injective (fun r : ℕ => 2 * r) := by
    intro a b h
    change 2 * a = 2 * b at h
    omega
  have hsub : (oddSquarefreeUpTo (M / 2)).image (fun r => 2 * r) ⊆
      evenSquarefree M := by
    intro m hm
    rcases mem_image.mp hm with ⟨r, hr, rfl⟩
    exact double_odd_squarefree_mem hr
  have hc : (oddSquarefreeUpTo (M / 2)).card ≤ (evenSquarefree M).card := by
    simpa only [card_image_of_injective _ hinj] using card_le_card hsub
  have hc' : ((oddSquarefreeUpTo (M / 2)).card : ℝ) ≤
      ((evenSquarefree M).card : ℝ) := by exact_mod_cast hc
  have hh : M ≤ 3 * (M / 2) := by omega
  have hh' : (M : ℝ) ≤ 3 * ((M / 2 : ℕ) : ℝ) := by exact_mod_cast hh
  have ho := odd_squarefree_count (M / 2)
  linarith

/-- The reciprocal-square-root mass of the literal finite sieve. -/
theorem evenSquarefree_sum_inv_sqrt_lower (M : ℕ) (hM : 2 ≤ M) :
    Real.sqrt (M : ℝ) / 54 ≤ ∑ m ∈ evenSquarefree M, 1 / Real.sqrt (m : ℝ) := by
  classical
  have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMp
  have hc := evenSquarefree_card_lower M hM
  have hs : ((evenSquarefree M).card : ℝ) / Real.sqrt (M : ℝ) ≤
      ∑ m ∈ evenSquarefree M, 1 / Real.sqrt (m : ℝ) := by
    calc
      ((evenSquarefree M).card : ℝ) / Real.sqrt (M : ℝ) =
          ∑ m ∈ evenSquarefree M, (1 : ℝ) / Real.sqrt (M : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ ∑ m ∈ evenSquarefree M, 1 / Real.sqrt (m : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hmm := mem_Icc.mp (mem_filter.mp hm).1
        have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hle : (m : ℝ) ≤ M := by exact_mod_cast hmm.2
        exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hmp) (Real.sqrt_le_sqrt hle)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  apply le_trans ?_ hs
  apply (le_div_iff₀ hsM).mpr
  nlinarith

end DesertTargetAudit.V304
