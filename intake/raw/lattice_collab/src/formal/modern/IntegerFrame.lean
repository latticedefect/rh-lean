import LatticeIntegral

/-! The integer frame D = 2 C for the original octavian basis, with its exact
norm identity and the norm-three obstruction. All identities concern the
original integer coefficients used by `latticeN`. -/
namespace DesertOctavian
open scoped BigOperators

/-- Twice the V125 frame coordinate map, in the saved order of the eight axes. -/
def integerFrame (c : VecZ) : VecZ :=
  ![-c 1 + 8 * c 3 + 2 * c 5,
    -2 * c 0 + c 1 - 10 * c 3 - 4 * c 6,
    -c 1 + 2 * c 2 - 2 * c 3 - 2 * c 4 + 2 * c 5 - 4 * c 7,
    -c 1 + 4 * c 2 - 2 * c 3 + 2 * c 4 + 2 * c 5 - 4 * c 7,
    c 1 - 2 * c 2 + 2 * c 3 - 2 * c 5 + 4 * c 7,
    c 1,
    -c 1 + 4 * c 2 - 6 * c 3 - 2 * c 6,
    2 * c 0 + c 1 - 4 * c 2 + 6 * c 3 + 2 * c 6]

theorem integerFrame_sum_sq (c : VecZ) :
    ∑ i : Fin 8, integerFrame c i ^ 2 = 8 * latticeN c := by
  simp only [Fin.sum_univ_eight, integerFrame, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, latticeN]
  ring

theorem integerFrame_mod_two (c : VecZ) (i : Fin 8) :
    integerFrame c i % 2 = c 1 % 2 := by
  fin_cases i <;> norm_num [integerFrame] <;> omega

/-- Each nonzero multiple of m contributes at least m squared. -/
theorem sq_ge_sq_of_dvd_ne_zero {m z : ℤ} (hm : m ∣ z) (hz : z ≠ 0) :
    m ^ 2 ≤ z ^ 2 := by
  obtain ⟨k, rfl⟩ := hm
  have hk : k ≠ 0 := by intro h; simp [h] at hz
  have hk' : k ≤ -1 ∨ 1 ≤ k := by omega
  have hk2 : 1 ≤ k ^ 2 := by rcases hk' with h | h <;> nlinarith
  nlinarith [sq_nonneg m, mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hk2)]

/-- A universal finite-sum bound, independent of the lattice and its dimension. -/
theorem sum_sq_ge_card_mul_of_dvd_ne_zero {α : Type*} [Fintype α]
    [DecidableEq α] (f : α → ℤ) (s : Finset α) (m : ℤ)
    (hdvd : ∀ i ∈ s, m ∣ f i) (hne : ∀ i ∈ s, f i ≠ 0) :
    (s.card : ℤ) * m ^ 2 ≤ ∑ i, f i ^ 2 := by
  calc
    (s.card : ℤ) * m ^ 2 = ∑ _i ∈ s, m ^ 2 := by simp
    _ ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_le_sum fun i hi =>
      sq_ge_sq_of_dvd_ne_zero (hdvd i hi) (hne i hi)
    _ ≤ ∑ i, f i ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (by intro i _ _; exact sq_nonneg (f i))

/-- Five frame coordinates divisible by three force the original coefficient
c1 to be even at norm three. The residue-classification premise is explicit. -/
theorem norm_three_even_of_five_frame_dvd_three (c : VecZ)
    (hN : latticeN c = 3)
    (hcount : 5 ≤ (Finset.univ.filter (fun i => 3 ∣ integerFrame c i)).card) :
    2 ∣ c 1 := by
  by_contra hc
  have hp : c 1 % 2 ≠ 0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hc
  have hne (i : Fin 8) : integerFrame c i ≠ 0 := by
    intro hi
    have := integerFrame_mod_two c i
    rw [hi] at this
    exact hp this.symm
  have hbound := sum_sq_ge_card_mul_of_dvd_ne_zero (integerFrame c)
    (Finset.univ.filter (fun i => 3 ∣ integerFrame c i)) 3
    (by intro i hi; exact (Finset.mem_filter.mp hi).2) (by intro i _; exact hne i)
  rw [integerFrame_sum_sq, hN] at hbound
  have hc5 : (5 : ℤ) ≤ ((Finset.univ.filter (fun i => 3 ∣ integerFrame c i)).card : ℤ) := by
    exact_mod_cast hcount
  norm_num at hbound
  omega

/-- The eight raw axes, scaled by twelve, in the same order as `integerFrame`. -/
def frameAxis12 : Fin 8 → VecZ :=
  ![![0, 0, 0, 0, 0, 12, 0, 0],
    ![0, 0, 0, 4, 0, 0, -8, 0],
    ![0, 0, 4, 0, -12, 0, 0, -4],
    ![0, 0, 4, 0, 12, 0, 0, -4],
    ![0, 0, 8, 0, 0, 0, 0, 4],
    ![0, 12, 0, 0, 0, 0, 0, 0],
    ![12, 0, 0, -4, 0, 0, -4, 0],
    ![12, 0, 0, 4, 0, 0, 4, 0]]

/-- Exact reconstruction in raw integer coordinates. Physical scaling gives
`physicalVec (latticeVec c) = ∑ i, (D_i / 4) • physicalVec (frameAxis12 i)`. -/
theorem integerFrame_reconstruction (c : VecZ) (t : Fin 8) :
    4 * latticeVec c t = ∑ i : Fin 8, integerFrame c i * frameAxis12 i t := by
  fin_cases t <;>
    simp only [Fin.sum_univ_eight, integerFrame, frameAxis12, latticeVec_apply,
      Generations.octB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Under the seven original evenness constraints, all frame entries have
the same residue modulo four. -/
theorem integerFrame_mod_four_of_even (c : VecZ)
    (heven : ∀ i : Fin 8, i < 7 → 2 ∣ c i) (j : Fin 8) :
    integerFrame c j % 4 = c 1 % 4 := by
  have h0 := heven 0 (by decide)
  have h1 := heven 1 (by decide)
  have h2 := heven 2 (by decide)
  have h3 := heven 3 (by decide)
  have h4 := heven 4 (by decide)
  have h5 := heven 5 (by decide)
  have h6 := heven 6 (by decide)
  fin_cases j <;> norm_num [integerFrame] <;> omega

/-- The norm-two constraint rules out the common residue two modulo four. -/
theorem norm_two_frame_dvd_four (c : VecZ) (hN : latticeN c = 2)
    (heven : ∀ i : Fin 8, i < 7 → 2 ∣ c i) (j : Fin 8) :
    4 ∣ integerFrame c j := by
  have hmod := integerFrame_mod_four_of_even c heven
  have hc : 4 ∣ c 1 := by
    by_contra hc
    have hc2 := heven 1 (by decide)
    have hp : c 1 % 4 = 2 := by omega
    have hne (i : Fin 8) : integerFrame c i ≠ 0 := by
      have hi := hmod i
      rw [hp] at hi
      omega
    have hdvd (i : Fin 8) : 2 ∣ integerFrame c i := by
      have hi := hmod i
      rw [hp] at hi
      omega
    have hbound := sum_sq_ge_card_mul_of_dvd_ne_zero (integerFrame c)
      Finset.univ 2 (by intro i _; exact hdvd i) (by intro i _; exact hne i)
    rw [integerFrame_sum_sq, hN] at hbound
    norm_num at hbound
  have hcmod : c 1 % 4 = 0 := Int.emod_eq_zero_of_dvd hc
  exact Int.dvd_of_emod_eq_zero ((hmod j).trans hcmod)

/-- Integer coefficients of the eight positive axes in the original basis. -/
def frameAxisCoeff : Fin 8 → VecZ :=
  ![![0, 0, 0, 0, 0, 2, 0, 1],
    ![0, 0, 0, 2, 0, -8, -6, -5],
    ![0, 0, 2, 8, -2, -32, -20, -19],
    ![0, 0, 2, 8, 0, -32, -20, -19],
    ![0, 0, 4, 16, -2, -64, -40, -37],
    ![0, 4, 0, -6, 0, 26, 16, 15],
    ![2, 0, 0, -2, 0, 8, 4, 5],
    ![2, 0, 0, 2, 0, -8, -6, -5]]

/-- Reconstruction also holds before applying the original lattice basis. -/
theorem integerFrame_coefficient_reconstruction (c : VecZ) (t : Fin 8) :
    4 * c t = ∑ i : Fin 8, integerFrame c i * frameAxisCoeff i t := by
  fin_cases t <;>
    simp only [Fin.sum_univ_eight, integerFrame, frameAxisCoeff,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem latticeVec_frameAxisCoeff (i : Fin 8) :
    latticeVec (frameAxisCoeff i) = frameAxis12 i := by
  revert i
  decide

theorem latticeN_frameAxisCoeff (i : Fin 8) : latticeN (frameAxisCoeff i) = 2 := by
  revert i
  decide

/-- Norm two and the seven evenness constraints give a single signed frame axis. -/
theorem norm_two_integerFrame_single_axis (c : VecZ) (hN : latticeN c = 2)
    (heven : ∀ i : Fin 8, i < 7 → 2 ∣ c i) :
    ∃ j : Fin 8, (integerFrame c j = 4 ∨ integerFrame c j = -4) ∧
      ∀ i : Fin 8, i ≠ j → integerFrame c i = 0 := by
  have hsum : ∑ i : Fin 8, integerFrame c i ^ 2 = 16 := by
    rw [integerFrame_sum_sq, hN]
    norm_num
  have hex : ∃ j : Fin 8, integerFrame c j ≠ 0 := by
    by_contra h
    push_neg at h
    simp only [h, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hsum
    norm_num at hsum
  obtain ⟨j, hj⟩ := hex
  have hlow := sq_ge_sq_of_dvd_ne_zero (norm_two_frame_dvd_four c hN heven j) hj
  have hupp : integerFrame c j ^ 2 ≤ 16 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (integerFrame c i)) (Finset.mem_univ j)
  have hval : integerFrame c j = 4 ∨ integerFrame c j = -4 := by
    have heq : integerFrame c j ^ 2 = (4 : ℤ) ^ 2 := by norm_num at hlow; omega
    exact (sq_eq_sq_iff_eq_or_eq_neg).mp heq
  refine ⟨j, hval, ?_⟩
  intro i hij
  have hpair : integerFrame c i ^ 2 + integerFrame c j ^ 2 ≤ 16 := by
    calc
      _ = ∑ k ∈ ({i, j} : Finset (Fin 8)), integerFrame c k ^ 2 := by
        simp [hij]
      _ ≤ ∑ k : Fin 8, integerFrame c k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (by intro k _ _; exact sq_nonneg (integerFrame c k))
      _ = 16 := hsum
  nlinarith [sq_nonneg (integerFrame c i)]

/-- The sixteen signed axes are exhaustive under the explicit seven-even
residue restriction. This theorem does not prove that residue restriction. -/
theorem norm_two_signed_axis_of_even (c : VecZ) (hN : latticeN c = 2)
    (heven : ∀ i : Fin 8, i < 7 → 2 ∣ c i) :
    ∃ j : Fin 8, c = frameAxisCoeff j ∨ c = -frameAxisCoeff j := by
  obtain ⟨j, hval, hzero⟩ := norm_two_integerFrame_single_axis c hN heven
  have hrec (t : Fin 8) : 4 * c t = integerFrame c j * frameAxisCoeff j t := by
    rw [integerFrame_coefficient_reconstruction]
    exact Finset.sum_eq_single j
      (by intro i _ hij; rw [hzero i hij, zero_mul]) (by simp)
  refine ⟨j, ?_⟩
  rcases hval with hpos | hneg
  · left
    funext t
    have ht := hrec t
    rw [hpos] at ht
    omega
  · right
    funext t
    have ht := hrec t
    rw [hneg] at ht
    simp only [Pi.neg_apply]
    omega

end DesertOctavian
