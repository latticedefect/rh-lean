import Mathlib

open Complex Finset

namespace Generations

/-!
# The family of all half-solutions (2026-10-29 (50))

Owner: "Go! This is precisely where we discover new math." (Keep every half-solution at once, never choosing.)

At height `t` the prime `p` has two half-clocks `±φ_p`, `φ_p = p^{−it/2}`. A **sign solution** is `ε : primes → Bool`,
giving `sg(ε_p)·φ_p` at every prime (`sg true = 1`, `sg false = −1`); all `2^k` of them square to the same clocks.

* `sign_monomial_sum`: `Σ_ε ∏_i sg(ε_i)^{a_i} = 2^k` if every `a_i` is even, else `0`.
* `sign_sum_mul`: `Σ_ε (Σ_i sg(ε_i) v_i)(Σ_j sg(ε_j) w_j) = 2^k Σ_i v_i w_i`. Across the whole family, the interference
  between different primes cancels exactly; only the diagonal survives.
* **The gate is a statement about the whole family at once.** With the half-magnetization
  `H_ε = Σ_p sg(ε_p)·√(log p/√p)·φ_p` of the solution `ε`:
  - `magnet_eq_family`: `2^k·magnet = Re Σ_ε H_ε²` (the anchor-flattening of the cloud `{H_ε}`);
  - `fullW_eq_family`: `2^k·W = Σ_ε |H_ε|²` (its energy);
  - **`sineMass_eq_family`**: `2^k·sineMass = Σ_ε (Im H_ε)²`.
  The sine floor says the cloud of all half-solutions cannot flatten onto the anchor's line.
* **Integers.** `lam ε n = ∏_{p∈S} sg(ε_p)^{v_p(n)}` is completely multiplicative (`lam_mul`) and squares to `1`
  (`lam_sq`). **`lam_avg`**: `Σ_ε lam ε n = 2^{|S|}` if every exponent of `n` at `S` is even, else `0`.
  `family_sum_avg`: summed over any finite set of integers with any weights, the whole family keeps exactly the integers
  whose exponents are all even, i.e. (for `S`-smooth `n`) the squares, the half-dimensional set.
* **`halfEuler_mul_opposite`**: every half-solution times its opposite is the whole, `L_ε(s/2)·L_{−ε}(s/2) = ∏(1 − p^{−s})⁻¹`.
  The Euler product factors into halves in `2^{|S|}` ways, all exact.
* `walsh_orth`, `walsh_parseval`, `lam_eq_walsh`, **`integer_parseval`**: across the family, integer sums split exactly by
  squarefree kernel (the odd-exponent set `oddSet n`). Every `n` is kernel × square: the kernel carries the sign (the many
  solutions), the square is sign-free (the whole).
* `exists_sq_of_even_factorization`, `even_factorization_sq`, `family_avg_squares`: over the primes `≤ N`, the family
  average of any integer sum up to `N` keeps exactly the squares `m², m ≤ √N`.
* **`rs_sum_is_family_avg`**: `Σ_ε Σ_{n≤N} λ_ε(n) n^{−¼−it/2} = 2^{|S|} Σ_{m≤√N} m^{−½−it}`. At `N = ⌊t/2π⌋` this is ζ's
  Riemann–Siegel main sum: the functional equation's protected sum is the average of all half-solutions, and the cut
  `√(t/2π)` is where the squares of `[1, t/2π]` end (the half-dimension of the range).
-/

/-- The sign of a Boolean choice. -/
noncomputable def sg (b : Bool) : ℂ := bif b then 1 else -1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

lemma conj_sg (b : Bool) : (starRingEnd ℂ) (sg b) = sg b := by cases b <;> simp [sg]

theorem sign_monomial_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) :
    ∑ ε : ι → Bool, ∏ i, sg (ε i) ^ a i = if (∀ i, Even (a i)) then 2 ^ Fintype.card ι else 0 := by
  rw [← Fintype.prod_sum (fun i (b : Bool) => sg b ^ a i)]
  simp only [Fintype.sum_bool, sg, cond_true, cond_false, one_pow]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun i _ => show (1 : ℂ) + (-1) ^ a i = 2 by rw [(h i).neg_one_pow]; norm_num)]
    simp
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [(Nat.not_even_iff_odd.mp hi).neg_one_pow]; ring

theorem sign_pair_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ ε : ι → Bool, sg (ε i) * sg (ε j) = if i = j then 2 ^ Fintype.card ι else 0 := by
  have h : ∀ ε : ι → Bool, sg (ε i) * sg (ε j) =
      ∏ l, sg (ε l) ^ ((if l = i then 1 else 0) + (if l = j then 1 else 0)) := by
    intro ε
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl (fun ε _ => h ε), sign_monomial_sum]
  by_cases hij : i = j
  · subst hij
    have hev : ∀ l, Even ((if l = i then 1 else 0) + (if l = i then 1 else 0)) := by
      intro l; by_cases hl : l = i <;> simp [hl]
    rw [if_pos hev, if_pos rfl]
  · have hodd : ¬ ∀ l, Even ((if l = i then 1 else 0) + (if l = j then 1 else 0)) := by
      intro h; have := h i; simp [hij] at this
    rw [if_neg hodd, if_neg hij]

/-- **Across the whole family, cross-prime interference cancels exactly.** -/
theorem sign_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    ∑ ε : ι → Bool, (∑ i, sg (ε i) * v i) * (∑ j, sg (ε j) * w j) =
      2 ^ Fintype.card ι * ∑ i, v i * w i := by
  calc ∑ ε : ι → Bool, (∑ i, sg (ε i) * v i) * (∑ j, sg (ε j) * w j)
      = ∑ ε : ι → Bool, ∑ i, ∑ j, (sg (ε i) * sg (ε j)) * (v i * w j) := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, (∑ ε : ι → Bool, sg (ε i) * sg (ε j)) * (v i * w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ = 2 ^ Fintype.card ι * ∑ i, v i * w i := by
        simp only [sign_pair_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum]

lemma gw_nonneg (p : ℕ) : 0 ≤ gw p := div_nonneg (Real.log_natCast_nonneg p) (Real.sqrt_nonneg _)

lemma clockU_re (t u : ℝ) : (clockU t u).re = Real.cos (t * u) := by
  unfold clockU
  rw [show (-((t : ℂ) * u) * I) = ((-(t * u) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg]

lemma normSq_halfClockU (t u : ℝ) : Complex.normSq (halfClockU t u) = 1 := by
  unfold halfClockU
  rw [show (-((t : ℂ) / 2 * u) * I) = ((-(t / 2 * u) : ℝ) : ℂ) * I by push_cast; ring, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The half-clock vector `√(log p/√p)·φ_p`. -/
noncomputable def familyVec (t : ℝ) (p : ℕ) : ℂ := (Real.sqrt (gw p) : ℂ) * halfClockU t (Real.log p)

/-- The half-magnetization of the sign solution `ε`. -/
noncomputable def halfMag (N : ℕ) (t : ℝ) (ε : primesUpTo N → Bool) : ℂ :=
  ∑ p : primesUpTo N, sg (ε p) * familyVec t p

lemma familyVec_sq (t : ℝ) (p : ℕ) : familyVec t p ^ 2 = (gw p : ℂ) * clockU t (Real.log p) := by
  unfold familyVec
  rw [mul_pow, halfClock_sq, ← Complex.ofReal_pow, Real.sq_sqrt (gw_nonneg p)]

lemma familyVec_mul_conj (t : ℝ) (p : ℕ) : familyVec t p * (starRingEnd ℂ) (familyVec t p) = (gw p : ℂ) := by
  rw [Complex.mul_conj, familyVec, Complex.normSq_mul, normSq_halfClockU, mul_one, Complex.normSq_ofReal,
    Real.mul_self_sqrt (gw_nonneg p)]

theorem family_sq_sum (N : ℕ) (t : ℝ) :
    ∑ ε : primesUpTo N → Bool, halfMag N t ε ^ 2 =
      2 ^ Fintype.card (primesUpTo N) * ∑ p ∈ primesUpTo N, (gw p : ℂ) * clockU t (Real.log p) := by
  simp only [halfMag, sq]
  rw [sign_sum_mul]
  congr 1
  rw [← Finset.sum_coe_sort (primesUpTo N)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← sq, familyVec_sq]

/-- **The gate is the anchor-flattening of the cloud of all half-solutions.** -/
theorem magnet_eq_family (N : ℕ) (t : ℝ) :
    (2 : ℝ) ^ Fintype.card (primesUpTo N) * magnet N t =
      (∑ ε : primesUpTo N → Bool, halfMag N t ε ^ 2).re := by
  rw [family_sq_sum, show (2 : ℂ) ^ Fintype.card (primesUpTo N) =
    ((2 ^ Fintype.card (primesUpTo N) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  unfold magnet
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_ofReal_mul, clockU_re]

/-- **The family's energy is the full alignment `W`.** -/
theorem fullW_eq_family (N : ℕ) (t : ℝ) :
    (2 : ℝ) ^ Fintype.card (primesUpTo N) * fullW N =
      ∑ ε : primesUpTo N → Bool, Complex.normSq (halfMag N t ε) := by
  have h : ∑ ε : primesUpTo N → Bool, halfMag N t ε * (starRingEnd ℂ) (halfMag N t ε) =
      2 ^ Fintype.card (primesUpTo N) * ∑ p ∈ primesUpTo N, (gw p : ℂ) := by
    have hc : ∀ ε : primesUpTo N → Bool, (starRingEnd ℂ) (halfMag N t ε) =
        ∑ p : primesUpTo N, sg (ε p) * (starRingEnd ℂ) (familyVec t p) := by
      intro ε; simp only [halfMag, map_sum, map_mul, conj_sg]
    simp_rw [hc]
    simp only [halfMag]
    rw [sign_sum_mul]
    congr 1
    rw [← Finset.sum_coe_sort (primesUpTo N)]
    exact Finset.sum_congr rfl fun p _ => familyVec_mul_conj t p
  have h2 := congrArg Complex.re h
  simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re] at h2
  rw [h2, show (2 : ℂ) ^ Fintype.card (primesUpTo N) = ((2 ^ Fintype.card (primesUpTo N) : ℝ) : ℂ) by
    push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
  unfold fullW
  simp only [Complex.ofReal_re]

/-- **The sine floor is the vertical spread of the cloud of all half-solutions.** -/
theorem sineMass_eq_family (N : ℕ) (t : ℝ) :
    (2 : ℝ) ^ Fintype.card (primesUpTo N) * sineMass N t =
      ∑ ε : primesUpTo N → Bool, (halfMag N t ε).im ^ 2 := by
  have hm := magnet_eq_family N t
  have hw := fullW_eq_family N t
  have hs := magnet_eq_W_sub_two_sineMass N t
  have key : ∀ z : ℂ, Complex.normSq z - (z ^ 2).re = 2 * z.im ^ 2 := by
    intro z; rw [Complex.normSq_apply, sq, Complex.mul_re]; ring
  have hsum : ∑ ε : primesUpTo N → Bool, Complex.normSq (halfMag N t ε) -
      (∑ ε : primesUpTo N → Bool, halfMag N t ε ^ 2).re =
      2 * ∑ ε : primesUpTo N → Bool, (halfMag N t ε).im ^ 2 := by
    rw [Complex.re_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε _ => key _
  rw [← hm, ← hw, hs] at hsum
  linarith

/-- The completely multiplicative sign `λ_ε(n) = ∏_{p∈S} sg(ε_p)^{v_p(n)}`. -/
noncomputable def lam {S : Finset ℕ} (ε : S → Bool) (n : ℕ) : ℂ := ∏ p : S, sg (ε p) ^ n.factorization p

theorem lam_mul {S : Finset ℕ} (ε : S → Bool) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    lam ε (m * n) = lam ε m * lam ε n := by
  unfold lam
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add]

theorem lam_sq {S : Finset ℕ} (ε : S → Bool) (n : ℕ) : lam ε n ^ 2 = 1 := by
  unfold lam
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, sg_sq, one_pow]

/-- **The whole family keeps exactly the integers with all exponents even.** -/
theorem lam_avg {S : Finset ℕ} (n : ℕ) :
    ∑ ε : S → Bool, lam ε n = if (∀ p : S, Even (n.factorization p)) then 2 ^ S.card else 0 := by
  unfold lam
  rw [sign_monomial_sum, Fintype.card_coe]

theorem family_sum_avg {S : Finset ℕ} (A : Finset ℕ) (b : ℕ → ℂ) :
    ∑ ε : S → Bool, ∑ n ∈ A, lam ε n * b n =
      2 ^ S.card * ∑ n ∈ A with (∀ p : S, Even (n.factorization p)), b n := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, lam_avg, ite_mul, zero_mul]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

/-- A sign-twisted finite Euler product `L_ε(w) = ∏_{p∈S} (1 − sg(ε_p)·p^{−w})⁻¹` (one half-solution). -/
noncomputable def halfEuler {S : Finset ℕ} (ε : S → Bool) (w : ℂ) : ℂ :=
  ∏ p : S, (1 - sg (ε p) * (((p : ℕ) : ℝ) : ℂ) ^ (-w))⁻¹

/-- **Every half-solution times its opposite is the whole:** `L_ε(s/2)·L_{−ε}(s/2) = ∏_{p∈S}(1 − p^{−s})⁻¹`, for each
of the `2^{|S|}` sign solutions. -/
theorem halfEuler_mul_opposite {S : Finset ℕ} (ε : S → Bool) (s : ℂ) :
    halfEuler ε (s / 2) * halfEuler (fun p => !ε p) (s / 2) =
      ∏ p : S, (1 - (((p : ℕ) : ℝ) : ℂ) ^ (-s))⁻¹ := by
  unfold halfEuler
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← mul_inv, sg_not]
  congr 1
  have hx : ((((p : ℕ) : ℝ) : ℂ) ^ (-(s / 2))) ^ 2 = (((p : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  linear_combination (-((((p : ℕ) : ℝ) : ℂ) ^ (-(s / 2))) ^ 2) * sg_sq (ε p) - hx

/-- The Walsh character of a set `T`: `∏_{i∈T} sg(ε_i)`. For a set of primes it is the sign of the squarefree
kernel `∏_{p∈T} p` under the solution `ε`. -/
noncomputable def walsh {ι : Type*} (T : Finset ι) (ε : ι → Bool) : ℂ := ∏ i ∈ T, sg (ε i)

theorem walsh_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (T T' : Finset ι) :
    ∑ ε : ι → Bool, walsh T ε * walsh T' ε = if T = T' then 2 ^ Fintype.card ι else 0 := by
  have h : ∀ ε : ι → Bool, walsh T ε * walsh T' ε =
      ∏ i, sg (ε i) ^ ((if i ∈ T then 1 else 0) + (if i ∈ T' then 1 else 0)) := by
    intro ε
    simp only [walsh, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero]
    rw [Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun ε _ => h ε), sign_monomial_sum]
  have hiff : (∀ i, Even ((if i ∈ T then 1 else 0) + (if i ∈ T' then 1 else 0))) ↔ T = T' := by
    constructor
    · intro hev
      ext i
      have := hev i
      by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ T' <;> simp_all
    · rintro rfl i
      by_cases h1 : i ∈ T <;> simp [h1]
  by_cases hT : T = T'
  · rw [if_pos (hiff.mpr hT), if_pos hT]
  · rw [if_neg (fun h => hT (hiff.mp h)), if_neg hT]

/-- **Walsh–Parseval across the family.** -/
theorem walsh_parseval {ι : Type*} [Fintype ι] [DecidableEq ι] (B C : Finset ι → ℂ) :
    ∑ ε : ι → Bool, (∑ T : Finset ι, walsh T ε * B T) * (∑ T' : Finset ι, walsh T' ε * C T') =
      2 ^ Fintype.card ι * ∑ T : Finset ι, B T * C T := by
  calc ∑ ε : ι → Bool, (∑ T : Finset ι, walsh T ε * B T) * (∑ T' : Finset ι, walsh T' ε * C T')
      = ∑ ε : ι → Bool, ∑ T : Finset ι, ∑ T' : Finset ι, (walsh T ε * walsh T' ε) * (B T * C T') := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => ?_
        ring
    _ = ∑ T : Finset ι, ∑ T' : Finset ι, (∑ ε : ι → Bool, walsh T ε * walsh T' ε) * (B T * C T') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T' _ => ?_
        rw [Finset.sum_mul]
    _ = 2 ^ Fintype.card ι * ∑ T : Finset ι, B T * C T := by
        simp only [walsh_orth, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum]

/-- The odd-exponent set (squarefree kernel) of `n` at `S`. -/
noncomputable def oddSet {S : Finset ℕ} (n : ℕ) : Finset S := Finset.univ.filter fun p => Odd (n.factorization p)

theorem lam_eq_walsh {S : Finset ℕ} (ε : S → Bool) (n : ℕ) : lam ε n = walsh (oddSet n) ε := by
  unfold lam walsh oddSet
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases Nat.even_or_odd (n.factorization p) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [if_neg (Nat.not_odd_iff_even.mpr ⟨k, hk⟩), hk, ← two_mul, pow_mul, sg_sq, one_pow]
  · rw [if_pos ⟨k, hk⟩, hk, pow_succ, pow_mul, sg_sq, one_pow, one_mul]

/-- **The integer-level family splits exactly by squarefree kernel:** for any finite set `A` of integers and any
weights, `Σ_ε (Σ_{n∈A} λ_ε(n) b_n)(Σ_{n∈A} λ_ε(n) c_n) = 2^{|S|} Σ_T B_T C_T`, with `B_T = Σ_{n∈A, kernel T} b_n`. -/
theorem integer_parseval {S : Finset ℕ} (A : Finset ℕ) (b c : ℕ → ℂ) :
    ∑ ε : S → Bool, (∑ n ∈ A, lam ε n * b n) * (∑ n ∈ A, lam ε n * c n) =
      2 ^ S.card * ∑ T : Finset S, (∑ n ∈ A with oddSet n = T, b n) * (∑ n ∈ A with oddSet n = T, c n) := by
  have hsplit : ∀ (ε : S → Bool) (f : ℕ → ℂ),
      ∑ n ∈ A, lam ε n * f n = ∑ T : Finset S, walsh T ε * ∑ n ∈ A with oddSet n = T, f n := by
    intro ε f
    rw [← Finset.sum_fiberwise A (fun n => (oddSet n : Finset S))]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [lam_eq_walsh, (Finset.mem_filter.mp hn).2]
  simp only [hsplit]
  rw [walsh_parseval, Fintype.card_coe]

/-- An integer `n ≠ 0` whose prime exponents are all even is a perfect square. -/
theorem exists_sq_of_even_factorization {n : ℕ} (hn : n ≠ 0) (h : ∀ p, Even (n.factorization p)) :
    ∃ m, m ^ 2 = n := by
  refine ⟨n.factorization.prod (fun p k => p ^ (k / 2)), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (h p))]

theorem even_factorization_sq (m p : ℕ) : Even ((m ^ 2).factorization p) := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact even_two_mul _

/-- **Across all half-solutions on the primes `≤ N`, an integer sum up to `N` keeps exactly the squares.** -/
theorem family_avg_squares (N : ℕ) (b : ℕ → ℂ) :
    ∑ ε : (Nat.primesBelow (N + 1)) → Bool, ∑ n ∈ Finset.Icc 1 N, lam ε n * b n =
      2 ^ (Nat.primesBelow (N + 1)).card * ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), b (m ^ 2) := by
  rw [family_sum_avg]
  congr 1
  have hset : (Finset.Icc 1 N).filter
      (fun n => ∀ p : (Nat.primesBelow (N + 1)), Even (n.factorization p)) =
      (Finset.Icc 1 (Nat.sqrt N)).image (fun m => m ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hN⟩, hev⟩
      have hall : ∀ p, Even (n.factorization p) := by
        intro p
        by_cases hp : p ∈ Nat.primesBelow (N + 1)
        · exact hev ⟨p, hp⟩
        · have h0 : n.factorization p = 0 := by
            by_contra hne
            apply hp
            have hpd := Nat.dvd_of_factorization_pos hne
            have hmem : p ∈ n.primeFactors := by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
            rw [Nat.mem_primesBelow]
            exact ⟨by have := Nat.le_of_dvd (by omega) hpd; omega, Nat.prime_of_mem_primeFactors hmem⟩
          rw [h0]; exact Even.zero
      obtain ⟨m, hm⟩ := exists_sq_of_even_factorization (by omega) hall
      refine ⟨m, ⟨?_, ?_⟩, hm⟩
      · rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp at hm; omega
        · exact h0
      · exact Nat.le_sqrt'.mpr (by rw [hm]; exact hN)
    · rintro ⟨m, ⟨h1, hm⟩, rfl⟩
      refine ⟨⟨Nat.one_le_pow _ _ h1, Nat.le_sqrt'.mp hm⟩, fun p => even_factorization_sq m p⟩
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.pow_left_injective two_ne_zero hxy

theorem natCast_sq_cpow (m : ℕ) (w : ℂ) : (((m ^ 2 : ℕ) : ℝ) : ℂ) ^ w = ((m : ℝ) : ℂ) ^ (2 * w) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases hw : w = 0
    · simp [hw]
    · simp [Complex.zero_cpow hw, Complex.zero_cpow (mul_ne_zero two_ne_zero hw)]
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : ((((m ^ 2 : ℕ) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hm 2).ne'
    have h2 : (((m : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
      ← Complex.ofReal_log (x := ((m ^ 2 : ℕ) : ℝ)) (by positivity), ← Complex.ofReal_log hm'.le]
    congr 1
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring

/-- **The Riemann–Siegel main sum is the average of all half-solutions.** With `S` the primes `≤ N`:
`Σ_ε Σ_{n≤N} λ_ε(n)·n^{−¼−it/2} = 2^{|S|}·Σ_{m≤√N} m^{−½−it}`. At `N = ⌊t/2π⌋` the right side is ζ's Riemann–Siegel main
sum, and its cut `√(t/2π)` appears as the end of the squares in `[1, t/2π]`. -/
theorem rs_sum_is_family_avg (N : ℕ) (t : ℝ) :
    ∑ ε : (Nat.primesBelow (N + 1)) → Bool,
        ∑ n ∈ Finset.Icc 1 N, lam ε n * ((n : ℝ) : ℂ) ^ (-((1 / 4 : ℂ) + t / 2 * I)) =
      2 ^ (Nat.primesBelow (N + 1)).card *
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ((m : ℝ) : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) := by
  rw [family_avg_squares N (fun n => ((n : ℝ) : ℂ) ^ (-((1 / 4 : ℂ) + t / 2 * I)))]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [natCast_sq_cpow]
  congr 1
  ring

end Generations
