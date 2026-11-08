import Mathlib

/-!
# The twisted Legendre identity: primes of a shell = the lattice sieved by its own small primes (V58)

* `sum_Ioc_filter_dvd`: the multiples of `d` in `(A, B]` are `d·m`, `m ∈ (⌊A/d⌋, ⌊B/d⌋]`.
* `coprime_indicator_eq`: inclusion–exclusion, `[no p ∈ S divides n] = Σ_{T ⊆ S} (-1)^{|T|} [∏T ∣ n]` (distinct primes).
* `twisted_legendre`: `Σ_{A<n≤B, no p∈S divides n} n^{-s} = Σ_{T⊆S} (-1)^{|T|} (∏T)^{-s} Σ_{⌊A/∏T⌋<m≤⌊B/∏T⌋} m^{-s}`.
* `filter_prime_eq_sieve`: if `B ≤ z²` and `z ≤ A`, the integers of `(A, B]` with no prime factor `≤ z` are exactly the
  primes of `(A, B]`.
* `prime_shell_legendre`: hence the twisted prime shell sum is the lattice `ℤ`, rescaled by every squarefree `d = ∏T`
  built from the primes `≤ z`, with signs `(-1)^{|T|}`.
* `prime_shell_legendre_split` / `norm_rescaled_intMiss_le`: each rescaled lattice sum is its density integral plus its
  lattice remainder `intMiss`, and every remainder with `∏T ≤ A` is pinned by `norm_intMiss_le`.
-/

open Complex Finset

namespace Generations

lemma sum_Ioc_filter_dvd {d : ℕ} (hd : 0 < d) (A B : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ (Finset.Ioc A B).filter (fun n => d ∣ n), f n =
      ∑ m ∈ Finset.Ioc (A / d) (B / d), f (d * m) := by
  symm
  refine Finset.sum_nbij' (fun m => d * m) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hm' : A / d < m ∧ m ≤ B / d := Finset.mem_Ioc.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
    · have := (Nat.div_lt_iff_lt_mul hd).mp hm'.1
      linarith [mul_comm m d]
    · have := (Nat.le_div_iff_mul_le hd).mp hm'.2
      linarith [mul_comm m d]
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hI : A < n ∧ n ≤ B := Finset.mem_Ioc.mp hn'.1
    obtain ⟨m, rfl⟩ := hn'.2
    show d * m / d ∈ Finset.Ioc (A / d) (B / d)
    rw [Nat.mul_div_cancel_left m hd]
    exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by linarith [mul_comm m d]),
      (Nat.le_div_iff_mul_le hd).mpr (by linarith [mul_comm m d])⟩
  · intro m _; exact Nat.mul_div_cancel_left m hd
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m _; rfl

/-- Inclusion–exclusion over a finite set of distinct primes. -/
lemma coprime_indicator_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℂ) else 0) =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0) := by
  have h1 : (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℂ) else 0) =
      ∏ p ∈ S, ((-(if p ∣ n then (1 : ℂ) else 0)) + 1) := by
    have : ∏ p ∈ S, ((-(if p ∣ n then (1 : ℂ) else 0)) + 1) = ∏ p ∈ S, (if ¬ p ∣ n then (1 : ℂ) else 0) := by
      refine Finset.prod_congr rfl (fun p _ => ?_)
      split_ifs <;> simp_all
    rw [this, Finset.prod_boole]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  rw [Finset.prod_const_one, mul_one]
  have hneg : ∏ p ∈ T, (-(if p ∣ n then (1 : ℂ) else 0)) =
      (-1 : ℂ) ^ T.card * ∏ p ∈ T, (if p ∣ n then (1 : ℂ) else 0) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => by ring)
  rw [hneg, Finset.prod_boole]
  congr 1
  have hiff : (∀ p ∈ T, p ∣ n) ↔ (∏ p ∈ T, p) ∣ n := by
    constructor
    · intro h
      exact Finset.prod_primes_dvd n (fun p hp => (hS p (hTS hp)).prime) h
    · intro h p hp
      exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
  simp only [hiff]

lemma prod_primes_pos (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : 0 < ∏ p ∈ T, p :=
  Finset.prod_pos (fun p hp => (hT p hp).pos)

/-- **Twisted Legendre identity.** -/
theorem twisted_legendre (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (A B : ℕ) (s : ℂ) :
    ∑ n ∈ (Finset.Ioc A B).filter (fun n => ∀ p ∈ S, ¬ p ∣ n), (n : ℂ) ^ (-s) =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * ((((∏ p ∈ T, p : ℕ)) : ℂ) ^ (-s) *
        ∑ m ∈ Finset.Ioc (A / ∏ p ∈ T, p) (B / ∏ p ∈ T, p), (m : ℂ) ^ (-s)) := by
  rw [Finset.sum_filter]
  have step1 : ∑ n ∈ Finset.Ioc A B, (if ∀ p ∈ S, ¬ p ∣ n then (n : ℂ) ^ (-s) else 0) =
      ∑ n ∈ Finset.Ioc A B, ∑ T ∈ S.powerset,
        (-1 : ℂ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then (n : ℂ) ^ (-s) else 0) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have h := coprime_indicator_eq S hS n
    have : (if ∀ p ∈ S, ¬ p ∣ n then (n : ℂ) ^ (-s) else 0) =
        (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℂ) else 0) * (n : ℂ) ^ (-s) := by split_ifs <;> simp
    rw [this, h, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    split_ifs <;> simp
  rw [step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  have hd : 0 < ∏ p ∈ T, p := prod_primes_pos T (fun p hp => hS p (hTS hp))
  rw [← Finset.mul_sum, ← Finset.sum_filter, sum_Ioc_filter_dvd hd A B]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

/-- The primes `≤ z`. -/
def smallPrimes (z : ℕ) : Finset ℕ := (Finset.range (z + 1)).filter Nat.Prime

lemma mem_smallPrimes {z p : ℕ} : p ∈ smallPrimes z ↔ p ≤ z ∧ p.Prime := by
  simp [smallPrimes, Finset.mem_filter, Finset.mem_range]

/-- If `B ≤ z²` and `z ≤ A`, sieving `(A, B]` by the primes `≤ z` leaves exactly the primes of `(A, B]`. -/
theorem filter_prime_eq_sieve {A B z : ℕ} (hB : B ≤ z ^ 2) (hA : z ≤ A) :
    (Finset.Ioc A B).filter Nat.Prime =
      (Finset.Ioc A B).filter (fun n => ∀ p ∈ smallPrimes z, ¬ p ∣ n) := by
  ext n
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨hn, fun q hq hqn => ?_⟩
    obtain ⟨hqz, hqp⟩ := mem_smallPrimes.mp hq
    rcases hp.eq_one_or_self_of_dvd q hqn with h | h
    · exact hqp.one_lt.ne' h
    · omega
  · rintro ⟨hn, hsieve⟩
    refine ⟨hn, ?_⟩
    by_contra hnp
    have hn1 : 1 < n := by
      by_contra h1
      have hA0 : A = 0 := by omega
      have hz0 : z = 0 := by omega
      rw [hz0] at hB
      simp at hB
      omega
    have hmin := Nat.minFac_sq_le_self (by omega) hnp
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hmz : Nat.minFac n ≤ z := by
      by_contra hgt
      push_neg at hgt
      have : z ^ 2 < (Nat.minFac n) ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
      omega
    exact hsieve (Nat.minFac n) (mem_smallPrimes.mpr ⟨hmz, hmp⟩) (Nat.minFac_dvd n)

/-- **The primes of a shell are the lattice sieved by its own small primes.** -/
theorem prime_shell_legendre {A B z : ℕ} (hB : B ≤ z ^ 2) (hA : z ≤ A) (s : ℂ) :
    ∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, (n : ℂ) ^ (-s) =
      ∑ T ∈ (smallPrimes z).powerset, (-1 : ℂ) ^ T.card *
        ((((∏ p ∈ T, p : ℕ)) : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ioc (A / ∏ p ∈ T, p) (B / ∏ p ∈ T, p), (m : ℂ) ^ (-s)) := by
  rw [filter_prime_eq_sieve hB hA]
  exact twisted_legendre (smallPrimes z) (fun p hp => (mem_smallPrimes.mp hp).2) A B s

/-- Each rescaled lattice sum = its density integral + its lattice remainder. -/
theorem prime_shell_legendre_split {A B z : ℕ} (hB : B ≤ z ^ 2) (hA : z ≤ A) (s : ℂ) :
    ∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, (n : ℂ) ^ (-s) =
      ∑ T ∈ (smallPrimes z).powerset, (-1 : ℂ) ^ T.card *
        ((((∏ p ∈ T, p : ℕ)) : ℂ) ^ (-s) *
          (intDensity (A / ∏ p ∈ T, p) (B / ∏ p ∈ T, p) s + intMiss (A / ∏ p ∈ T, p) (B / ∏ p ∈ T, p) s)) := by
  rw [prime_shell_legendre hB hA s]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  congr 2
  unfold intMiss; ring

/-- **The pinned zone.** For every `d = ∏T ≤ A` the rescaled shell starts at `⌊A/d⌋ ≥ 1`, and its lattice remainder is
pinned: `‖intMiss‖ ≤ (⌊B/d⌋ - ⌊A/d⌋) ‖s‖ ⌊A/d⌋^{-Re s - 1}`. -/
theorem norm_rescaled_intMiss_le {A B d : ℕ} (hd : 0 < d) (hdA : d ≤ A) (hAB : A ≤ B) {s : ℂ} (hs : 0 < s.re) :
    ‖intMiss (A / d) (B / d) s‖ ≤
      (((B / d : ℕ) : ℝ) - (A / d : ℕ)) * (‖s‖ * ((A / d : ℕ) : ℝ) ^ (-s.re - 1)) := by
  have h1 : 1 ≤ A / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdA)
  exact norm_intMiss_le h1 (Nat.div_le_div_right hAB) hs

/-! ## The Möbius-weighted rescaled lattices cancel exactly (V58c) -/

open scoped ArithmeticFunction.Moebius

open ArithmeticFunction in
/-- `Σ_{d ∣ n} μ(d) = 0` for `n ≥ 2`. -/
lemma sum_divisors_moebius_eq_zero {n : ℕ} (hn : 2 ≤ n) : ∑ d ∈ n.divisors, (μ d : ℂ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  rw [ArithmeticFunction.one_apply_ne (by omega)] at h
  exact_mod_cast h

/-- Rescaling back: `d^{-s} Σ_{m∈(⌊A/d⌋,⌊B/d⌋]} m^{-s} = Σ_{A<n≤B, d∣n} n^{-s}`. -/
lemma rescaled_lattice_eq {d : ℕ} (hd : 0 < d) (A B : ℕ) (s : ℂ) :
    (d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (m : ℂ) ^ (-s) =
      ∑ n ∈ (Finset.Ioc A B).filter (fun n => d ∣ n), (n : ℂ) ^ (-s) := by
  rw [sum_Ioc_filter_dvd hd A B, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

open ArithmeticFunction in
/-- **The Möbius-weighted rescaled lattices cancel exactly**: for every shell `(A, B]` with `A ≥ 1`,
`Σ_{1≤d≤B} μ(d) d^{-s} Σ_{⌊A/d⌋<m≤⌊B/d⌋} m^{-s} = 0`. Legendre's sieve keeps only the `√B`-smooth `d`; the primes' sum is
minus the part of this vanishing total carried by the other `d`. -/
theorem moebius_lattice_shell {A B : ℕ} (hA : 1 ≤ A) (s : ℂ) :
    ∑ d ∈ Finset.Icc 1 B, (μ d : ℂ) * ((d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (m : ℂ) ^ (-s)) = 0 := by
  have h1 : ∀ d ∈ Finset.Icc 1 B, (μ d : ℂ) * ((d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (m : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ioc A B, (if d ∣ n then (μ d : ℂ) * (n : ℂ) ^ (-s) else 0) := by
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [rescaled_lattice_eq hd0, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero (fun n hn => ?_)
  have hn' := Finset.mem_Ioc.mp hn
  have hdiv : (Finset.Icc 1 B).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, hn0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hn'.2⟩, h⟩
  rw [← Finset.sum_filter, hdiv, ← Finset.sum_mul, sum_divisors_moebius_eq_zero (by omega), zero_mul]

open ArithmeticFunction in
/-- The classical untwisted form: `Σ_{d ≤ N} μ(d) ⌊N/d⌋ = 1` for `N ≥ 1`. -/
theorem sum_moebius_mul_floor {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (μ d : ℤ) * (N / d : ℕ) = 1 := by
  have h1 : ∀ d ∈ Finset.Icc 1 N, (μ d : ℤ) * (N / d : ℕ) =
      ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then (μ d : ℤ) else 0) := by
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (Finset.Icc 1 N).filter (fun n => d ∣ n) = (Finset.Ioc 0 N).filter (fun n => d ∣ n) := by
      congr 1
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, (if d ∣ n then (μ d : ℤ) else 0) =
      if n = 1 then 1 else 0 := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hdiv : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, hn0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hn'.2⟩, h⟩
    rw [← Finset.sum_filter, hdiv]
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at h
    rw [h, ArithmeticFunction.one_apply]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℤ))]
  simp [Finset.mem_Icc, hN]

end Generations
