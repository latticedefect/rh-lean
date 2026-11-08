import Mathlib

/-!
V251 (P-MC1): the mixed-cell finite identities T1–T6.

Structural finite identities only. Every sum runs over `Finset.Icc 1 ⌊Y⌋₊`
(exact floor cutoff), with `w s k = (k : ℂ) ^ (-s)`, the original von Mangoldt
weights `Λ k` (cast `ℝ → ℂ`), Möbius `μ` (cast `ℤ → ℂ`) and the cell density
`(M : ℂ) / (Nat.totient M : ℂ)` written with explicit complex casts (never
natural-number division).

* T1 `mixedCell_split`: `Σ (Λ k - 1) w k = R + PP + B`.
* T2 `PP_eq_primePowers`: the non-coprime prime-power part is the sum over
  `p ∣ M`, `1 ≤ a ≤ Nat.log p ⌊Y⌋₊` of `log p · (p^a)^(-s)`.
* T3 `U_eq_moebius`: the coprime twisted count is the Möbius-rescaled lattice;
  `U_eq_powerset` is the same identity in the inclusion–exclusion shape of
  `Generations.twisted_legendre` (formal/legacy/Generations/components/Sieve.lean:78),
  via the reindexing lemma `sum_divisors_moebius_eq_sum_powerset`.
* T4 `liouv_affine_gcd`: Liouville on the affine cell `M n + j`.
* T5 `liouvPair_block_prod`: block product of adjacent Liouville pairs.
* T6 `ramanujan_liouv_sum`: Ramanujan-twisted Liouville sum for squarefree `q`.

No estimate, no RH node.
-/

noncomputable section

open Finset

namespace DesertTargetAudit.V251

/-! ### Local definitions (M1, M3, M4) -/

/-- Liouville `λ n = (-1) ^ Ω n` (M3). Note `liouv 0 = 1` since `Ω 0 = 0`. -/
def liouv (n : ℕ) : ℤ := (-1) ^ (ArithmeticFunction.cardFactors n)

/-- Ramanujan sum `c_q(n) = Σ_{d ∣ gcd(q, n)} μ(q / d) d` (M4). -/
def ramSum (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, ArithmeticFunction.moebius (q / d) * d

/-- The twist weight `w s k = k ^ (-s)` (M1). -/
def w (s : ℂ) (k : ℕ) : ℂ := (k : ℂ) ^ (-s)

/-- Coprime twisted count `U M Y s = Σ_{k ≤ Y, (k, M) = 1} w k`. -/
def U (M : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊Y⌋₊ with Nat.Coprime k M, w s k

/-- Coprime twisted prime-power sum `UL M Y s = Σ_{k ≤ Y, (k, M) = 1} Λ k w k`. -/
def UL (M : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊Y⌋₊ with Nat.Coprime k M, (ArithmeticFunction.vonMangoldt k : ℂ) * w s k

/-- Cell residual `R = UL - (M / φ M) U`. -/
def R (M : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  UL M Y s - ((M : ℂ) / (Nat.totient M : ℂ)) * U M Y s

/-- Non-coprime prime-power part `PP = Σ_{k ≤ Y, (k, M) ≠ 1} Λ k w k`. -/
def PP (M : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊Y⌋₊ with ¬ Nat.Coprime k M, (ArithmeticFunction.vonMangoldt k : ℂ) * w s k

/-- Density boundary term `B = (M / φ M) U - Σ_{k ≤ Y} w k`. -/
def B (M : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  ((M : ℂ) / (Nat.totient M : ℂ)) * U M Y s - ∑ k ∈ Icc 1 ⌊Y⌋₊, w s k

/-- Adjacent Liouville pair `a k = λ k λ (k + 1)` (T5). -/
def liouvPair (k : ℕ) : ℤ := liouv k * liouv (k + 1)

/-! ### T1 -/

/-- **T1.** The compensated twisted sum splits into the cell residual, the
non-coprime prime-power part and the density boundary term. -/
theorem mixedCell_split (s : ℂ) (M : ℕ) (_hM : 1 ≤ M) (Y : ℝ) :
    ∑ k ∈ Icc 1 ⌊Y⌋₊, ((ArithmeticFunction.vonMangoldt k : ℂ) - 1) * w s k =
      R M Y s + PP M Y s + B M Y s := by
  have h := Finset.sum_filter_add_sum_filter_not (Icc 1 ⌊Y⌋₊) (fun k => Nat.Coprime k M)
    (fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * w s k)
  simp only [R, PP, B, UL, sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [← h]
  ring

/-! ### T2 -/

/-- **T2.** The non-coprime prime-power part, reindexed by `(p, a)` with
`p ∣ M` prime and `1 ≤ a ≤ Nat.log p ⌊Y⌋₊`. -/
theorem PP_eq_primePowers (s : ℂ) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) :
    PP M Y s = ∑ p ∈ M.primeFactors, ∑ a ∈ Icc 1 (Nat.log p ⌊Y⌋₊),
      (Real.log p : ℂ) * ((p ^ a : ℕ) : ℂ) ^ (-s) := by
  have hM0 : M ≠ 0 := by omega
  rw [PP, Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 ^ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, a⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primeFactors] at hx
    obtain ⟨⟨hp, hpM, -⟩, ha1, ha⟩ := hx
    have hN : ⌊Y⌋₊ ≠ 0 := by
      intro h0
      rw [h0, Nat.log_zero_right] at ha
      omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero),
      Nat.pow_le_of_le_log hN ha⟩, ?_⟩
    rw [Nat.coprime_pow_left_iff (by omega), hp.coprime_iff_not_dvd]
    exact not_not.mpr hpM
  · rintro ⟨p, a⟩ hx _ ⟨q, b⟩ hy _ hxy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primeFactors] at hx hy
    obtain ⟨⟨hp, -, -⟩, ha1, -⟩ := hx
    obtain ⟨⟨hq, -, -⟩, hb1, -⟩ := hy
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hp hq hxy
    rfl
  · intro k hk hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, hcop⟩ := hk
    have hΛ : ArithmeticFunction.vonMangoldt k ≠ 0 := by
      intro h0
      apply hne
      simp [h0]
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hpM : p ∣ M := by
      rw [Nat.coprime_pow_left_iff ha, hp.coprime_iff_not_dvd] at hcop
      exact not_not.mp hcop
    refine ⟨⟨p, a⟩, ?_, ?_, rfl⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primeFactors]
      exact ⟨⟨hp, hpM, hM0⟩, ha, Nat.le_log_of_pow_le hp.one_lt hkN⟩
    · rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp] at hne
      exact hne
  · rintro ⟨p, a⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_primeFactors] at hx
    obtain ⟨⟨hp, -, -⟩, ha1, -⟩ := hx
    simp only [w]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]

/-! ### Divisor-sum infrastructure for T3 and T6 -/

/-- Multiples of `d ≠ 0` in `[1, N]` are `d m`, `m ∈ [1, N / d]`. -/
theorem sum_filter_dvd_Icc {d : ℕ} (hd : d ≠ 0) (N : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Icc 1 N with d ∣ k, f k = ∑ m ∈ Icc 1 (N / d), f (d * m) := by
  symm
  refine Finset.sum_nbij' (fun m => d * m) (fun k => k / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd (by omega)), ?_⟩,
      Nat.dvd_mul_right d m⟩
    calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hm.2
      _ ≤ N := Nat.mul_div_le N d
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, c, rfl⟩ := hk
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hk1
    simp only [Finset.mem_Icc, Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hd)]
    exact ⟨Nat.one_le_iff_ne_zero.mpr hc, (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr
      (by rw [mul_comm]; exact hkN)⟩
  · intro m _
    exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd)
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro m _
    rfl

/-- Swap `Σ_{k ∈ [1, N]} Σ_{d ∣ gcd(k, M)}` into `Σ_{d ∣ M} Σ_{k ∈ [1, N], d ∣ k}`. -/
theorem sum_Icc_gcd_divisors_comm {M : ℕ} (hM : M ≠ 0) (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ k ∈ Icc 1 N, ∑ d ∈ (Nat.gcd k M).divisors, F k d =
      ∑ d ∈ M.divisors, ∑ k ∈ Icc 1 N with d ∣ k, F k d := by
  refine Finset.sum_comm' ?_
  intro k d
  simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hk, ⟨hdk, hdM⟩, -⟩
    exact ⟨⟨hk, hdk⟩, hdM, hM⟩
  · rintro ⟨⟨hk, hdk⟩, hdM, -⟩
    exact ⟨hk, ⟨hdk, hdM⟩, Nat.gcd_ne_zero_right hM⟩

/-- Coprimality indicator by Möbius over the divisors of the gcd. -/
theorem sum_moebius_gcd_divisors (k M : ℕ) :
    ∑ d ∈ (Nat.gcd k M).divisors, (ArithmeticFunction.moebius d : ℂ) =
      if Nat.Coprime k M then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply
    (f := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (x := Nat.gcd k M)
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  simp only [ArithmeticFunction.intCoe_apply] at h
  -- `Nat.Coprime k M` unfolds to `Nat.gcd k M = 1`; `rw` closes the goal by `rfl`.
  rw [← h]

/-- The real floor of `Y / d` is the natural quotient `⌊Y⌋₊ / d`. -/
theorem floor_div_cast (Y : ℝ) (d : ℕ) : ⌊Y / (d : ℝ)⌋₊ = ⌊Y⌋₊ / d :=
  Nat.floor_div_natCast Y d

/-! ### T3 -/

/-- **T3.** The coprime twisted count is the Möbius-rescaled lattice sum.

This re-proves, over `Icc 1 ⌊Y⌋₊` and the divisors of `M`, the twisted
Legendre identity `Generations.twisted_legendre`
(formal/legacy/Generations/components/Sieve.lean:78). That lemma lives in the
legacy merged `Generations` context, which is not a separately importable
Mathlib-only module of the hash-verified upstream build, so it is not imported
here; `U_eq_powerset` gives its subset-of-primes shape. -/
theorem U_eq_moebius (s : ℂ) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) :
    U M Y s = ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
      ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, (m : ℂ) ^ (-s) := by
  have hM0 : M ≠ 0 := by omega
  have h1 : U M Y s = ∑ k ∈ Icc 1 ⌊Y⌋₊, ∑ d ∈ (Nat.gcd k M).divisors,
      (ArithmeticFunction.moebius d : ℂ) * w s k := by
    rw [U, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_mul, sum_moebius_gcd_divisors]
    split_ifs <;> simp
  rw [h1, sum_Icc_gcd_divisors_comm hM0]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
  rw [sum_filter_dvd_Icc hd0, floor_div_cast, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [w, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

/-- Reindexing (R3): Möbius-weighted divisor sums of `M ≠ 0` are sums over
subsets `T` of `M.primeFactors`, with `μ (∏ T) = (-1) ^ |T|`. -/
theorem sum_divisors_moebius_eq_sum_powerset {M : ℕ} (hM : M ≠ 0) (f : ℕ → ℂ) :
    ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * f d =
      ∑ T ∈ M.primeFactors.powerset, (-1 : ℂ) ^ T.card * f (∏ p ∈ T, p) := by
  -- `μ` of a squarefree number is `(-1)` to the number of its prime factors.
  have hμ : ∀ n : ℕ, Squarefree n →
      (ArithmeticFunction.moebius n : ℂ) = (-1 : ℂ) ^ n.primeFactors.card := by
    intro n hn
    rw [ArithmeticFunction.moebius_apply_of_squarefree hn,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn,
      ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, ← List.card_toFinset]
    push_cast
    rfl
  -- A product of a set of primes is squarefree.
  have hsq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
    intro T hT
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun p hp => (hT p hp).squarefree)
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hT p hp) (hT q hq)).mpr hpq)
  refine Finset.sum_bij_ne_zero (fun d _ _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd _
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hM)
  · intro d₁ _ h₁ d₂ _ h₂ h
    have s₁ : Squarefree d₁ := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
      (fun h0 => h₁ (by simp [h0]))
    have s₂ : Squarefree d₂ := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
      (fun h0 => h₂ (by simp [h0]))
    rw [← Nat.prod_primeFactors_of_squarefree s₁, ← Nat.prod_primeFactors_of_squarefree s₂]
    exact congrArg (fun T => ∏ p ∈ T, p) h
  · intro T hT hne
    have hTS : T ⊆ M.primeFactors := Finset.mem_powerset.mp hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hTS hp)
    have hd : ∏ p ∈ T, p ∣ M :=
      Finset.prod_primes_dvd M (fun p hp => (hTp p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hTS hp))
    have hpf : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod hTp
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨hd, hM⟩, ?_, hpf⟩
    rw [hμ _ (hsq T hTp), hpf]
    exact hne
  · intro d hd h
    have sd : Squarefree d := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
      (fun h0 => h (by simp [h0]))
    simp only
    rw [hμ d sd, Nat.prod_primeFactors_of_squarefree sd]

/-- **T3, subset-of-primes shape** (that of `Generations.twisted_legendre`,
formal/legacy/Generations/components/Sieve.lean:78, over `Icc 1 ⌊Y⌋₊`). -/
theorem U_eq_powerset (s : ℂ) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) :
    U M Y s = ∑ T ∈ M.primeFactors.powerset, (-1 : ℂ) ^ T.card *
      (((∏ p ∈ T, p : ℕ) : ℂ) ^ (-s) *
        ∑ m ∈ Icc 1 ⌊Y / ((∏ p ∈ T, p : ℕ) : ℝ)⌋₊, (m : ℂ) ^ (-s)) := by
  rw [U_eq_moebius s M hM Y]
  simp only [mul_assoc]
  exact sum_divisors_moebius_eq_sum_powerset (by omega)
    (fun d => (d : ℂ) ^ (-s) * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, (m : ℂ) ^ (-s))

/-! ### T4 and T5 -/

/-- `λ` is completely multiplicative on nonzero arguments. -/
theorem liouv_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : liouv (a * b) = liouv a * liouv b := by
  rw [liouv, liouv, liouv, ArithmeticFunction.cardFactors_mul ha hb, pow_add]

/-- `λ n ^ 2 = 1`. -/
theorem liouv_mul_self (n : ℕ) : liouv n * liouv n = 1 := by
  rw [liouv, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **T4.** Liouville on the affine cell `M n + j`, with `g = gcd(j, M)`. -/
theorem liouv_affine_gcd (M n j : ℕ) (h : M * n + j ≠ 0) :
    liouv (M * n + j) =
      liouv (Nat.gcd j M) * liouv ((M / Nat.gcd j M) * n + j / Nat.gcd j M) := by
  have hg : Nat.gcd j M ≠ 0 := by
    intro h0
    rw [Nat.gcd_eq_zero_iff] at h0
    obtain ⟨rfl, rfl⟩ := h0
    simp at h
  have heq : M * n + j = Nat.gcd j M * ((M / Nat.gcd j M) * n + j / Nat.gcd j M) := by
    rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right j M),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left j M)]
  rw [heq] at h ⊢
  exact liouv_mul hg (right_ne_zero_of_mul h)

/-- Telescoping: `∏_{j < k} a (m + j) = λ m λ (m + k)`. -/
theorem liouvPair_prod_range (m k : ℕ) :
    ∏ j ∈ Finset.range k, liouvPair (m + j) = liouv m * liouv (m + k) := by
  induction k with
  | zero => simp [liouv_mul_self]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, liouvPair, ← add_assoc]
    have h := liouv_mul_self (m + k)
    linear_combination (liouv m * liouv (m + k + 1)) * h

/-- **T5.** The block product of adjacent Liouville pairs over `[p n, p n + p)`
returns `a n = λ n λ (n + 1)`. -/
theorem liouvPair_block_prod (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    ∏ j ∈ Finset.range p, liouvPair (p * n + j) = liouvPair n := by
  rw [liouvPair_prod_range, show p * n + p = p * (n + 1) by ring,
    liouv_mul (by omega) (by omega), liouv_mul (by omega) (by omega), liouvPair]
  have h := liouv_mul_self p
  linear_combination (liouv n * liouv (n + 1)) * h

/-! ### T6 -/

/-- For squarefree `q` and `d ∣ q`: `μ q · μ (q / d) · λ d = 1`. -/
theorem moebius_mul_moebius_div_mul_liouv {q d : ℕ} (hq : Squarefree q) (hd : d ∣ q) :
    ArithmeticFunction.moebius q * ArithmeticFunction.moebius (q / d) * liouv d = 1 := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hq.ne_zero (zero_mul e)
  have he : d * e / d = e := Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)
  rw [he]
  have hcop : Nat.Coprime d e := Nat.coprime_of_squarefree_mul hq
  have sd : Squarefree d := hq.of_mul_left
  have se : Squarefree e := hq.of_mul_right
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  have h2 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree se
  have h3 : ArithmeticFunction.moebius d * liouv d = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree sd, liouv]
    exact liouv_mul_self d
  linear_combination (ArithmeticFunction.moebius e ^ 2) * h3 + h2

/-- **T6.** The Ramanujan-twisted Liouville sum for squarefree `q ≥ 1`. -/
theorem ramanujan_liouv_sum (s : ℂ) (q : ℕ) (hq : 1 ≤ q) (hsq : Squarefree q) (X : ℝ) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, ((liouv n : ℂ) * (ArithmeticFunction.moebius q : ℂ) * (ramSum q n : ℂ)) /
        (Nat.totient q : ℂ) * (n : ℂ) ^ (-s) =
      (Nat.totient q : ℂ)⁻¹ * ∑ d ∈ q.divisors, (d : ℂ) ^ (1 - s) *
        ∑ m ∈ Icc 1 ⌊X / (d : ℝ)⌋₊, (liouv m : ℂ) * (m : ℂ) ^ (-s) := by
  have hq0 : q ≠ 0 := by omega
  have h1 : ∀ n ∈ Icc 1 ⌊X⌋₊,
      ((liouv n : ℂ) * (ArithmeticFunction.moebius q : ℂ) * (ramSum q n : ℂ)) /
        (Nat.totient q : ℂ) * (n : ℂ) ^ (-s) =
      (Nat.totient q : ℂ)⁻¹ * ∑ d ∈ (Nat.gcd n q).divisors,
        (liouv n : ℂ) * (ArithmeticFunction.moebius q : ℂ) *
          (ArithmeticFunction.moebius (q / d) : ℂ) * (d : ℂ) * (n : ℂ) ^ (-s) := by
    intro n _
    rw [ramSum, Nat.gcd_comm q n]
    push_cast
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_Icc_gcd_divisors_comm hq0]
  congr 1
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
  have hkey := moebius_mul_moebius_div_mul_liouv hsq (Nat.dvd_of_mem_divisors hd)
  have hkeyC : (ArithmeticFunction.moebius q : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) *
      (liouv d : ℂ) = 1 := by
    exact_mod_cast hkey
  have hpow : (d : ℂ) ^ (1 - s) = (d : ℂ) * (d : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hd0), Complex.cpow_one]
  rw [sum_filter_dvd_Icc hd0, floor_div_cast, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm0 : m ≠ 0 := by
    simp only [Finset.mem_Icc] at hm
    omega
  rw [liouv_mul hd0 hm0, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, hpow]
  push_cast
  linear_combination ((d : ℂ) * (d : ℂ) ^ (-s) * (liouv m : ℂ) * (m : ℂ) ^ (-s)) * hkeyC

end DesertTargetAudit.V251
