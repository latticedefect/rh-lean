import Mathlib

/-!
# Rigidity, part 2: the coarse blocks and Möbius's own conservation laws (V73)

The coarse lattice piece of the prime error is grouped by the floor value `j = ⌊x/k⌋`. Block `j` is the interval
`⌊x/(j+1)⌋ < k ≤ ⌊x/j⌋`, on which the payback function is the line `log j! − y·H_j`.

* `block_filter_eq`, `block_sum_eq`: the block `⌊x/k⌋ = j` is `(⌊x/(j+1)⌋, ⌊x/j⌋]`, so a block sum is a difference of
  two partial sums at the scales `x/j` and `x/(j+1)`.
* **`coarse_telescoping`**: for every `J`, the density piece plus the blocks `j ≤ J` is
  `Σ_{n ≤ J} [log n · M(x/n) − (x/n)·m(x/n)] − log(J!)·M(x/(J+1)) − (1 + γ − H_J)·x·m(x/(J+1))`, with
  `M(y) = Σ_{k ≤ y} μ(k)` and `m(y) = Σ_{k ≤ y} μ(k)/k`. The prime error is assembled from Möbius at the scales `x/n`,
  one per integer `n`, weighted by that integer's own `log n` and density `1/n`.
* **`mertens_conservation`**: `Σ_{k ≤ x} M(x/k) = 1` for `x ≥ 1`, with no error term.
* **`mobHarm_conservation`**: `Σ_{k ≤ x} m(x/k)/k = 1` for `x ≥ 1`, with no error term.
* **`latticeResidual_sawtooth`**: `r(y) = (ρ_n − σ_n/2) − (θ − ½)·σ_n` with `n = ⌊y⌋`, `θ = y − n`.
* `latticeSigma_bounds`: `log n − 1 < σ_n < log n − 1 + 1/n`; `latticeMean_bounds`:
  `½ log(2π) − ½ − 1/(2n) < ρ_n − σ_n/2 < 3/2`. So the residual is a pinned mean term plus the centred sawtooth times
  `log n − 1`: the log-sawtooth.
* **`moebius_height_law`**: `Σ_{k ≤ N} k^{-s}·M_{N/k}(s) = 1` for every `s ∈ ℂ`: Möbius's zero-residual law at one height.
-/

open Finset

namespace Generations

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The Mertens function at a real scale: `M(y) = Σ_{k ≤ y} μ(k)`. -/
noncomputable def mertensR (y : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊y⌋₊, (μ k : ℝ)

/-- The Möbius harmonic sum at a real scale: `m(y) = Σ_{k ≤ y} μ(k)/k`. -/
noncomputable def mobHarm (y : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊y⌋₊, (μ k : ℝ) / k

lemma Icc_one_eq_Ioc_zero (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- The block `⌊x/k⌋ = j` is the interval `⌊x/(j+1)⌋ < k ≤ ⌊x/j⌋`. -/
lemma block_filter_eq {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 1 ≤ j) :
    (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ = j) = Ioc ⌊x / ((j : ℝ) + 1)⌋₊ ⌊x / j⌋₊ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hjge : (1 : ℝ) ≤ j := by exact_mod_cast hj
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hk1, -⟩, hfl⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [Nat.floor_eq_iff (div_nonneg hx hk0.le), le_div_iff₀ hk0, div_lt_iff₀ hk0] at hfl
    obtain ⟨h1, h2⟩ := hfl
    constructor
    · rw [Nat.floor_lt (div_nonneg hx hj1.le), div_lt_iff₀ hj1]
      nlinarith
    · rw [Nat.le_floor_iff (div_nonneg hx hj0.le), le_div_iff₀ hj0]
      nlinarith
  · rintro ⟨h1, h2⟩
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [Nat.floor_lt (div_nonneg hx hj1.le), div_lt_iff₀ hj1] at h1
    rw [Nat.le_floor_iff (div_nonneg hx hj0.le), le_div_iff₀ hj0] at h2
    refine ⟨⟨hk1, Nat.le_floor (by nlinarith)⟩, ?_⟩
    rw [Nat.floor_eq_iff (div_nonneg hx hk0.le), le_div_iff₀ hk0, div_lt_iff₀ hk0]
    constructor <;> nlinarith

/-- A block sum is the difference of the partial sums at the scales `x/j` and `x/(j+1)`. -/
lemma block_sum_eq {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 1 ≤ j) (f : ℕ → ℝ) :
    ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ = j), f k =
      ∑ k ∈ Icc 1 ⌊x / j⌋₊, f k - ∑ k ∈ Icc 1 ⌊x / ((j : ℝ) + 1)⌋₊, f k := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hle : ⌊x / ((j : ℝ) + 1)⌋₊ ≤ ⌊x / j⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_left hx hj0 (by linarith))
  rw [block_filter_eq hx hj, Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
    ← Finset.sum_Ioc_consecutive f (Nat.zero_le _) hle]
  ring

/-- **The coarse telescoping law**: the density piece plus the coarse blocks `⌊x/k⌋ ≤ J` equals
`Σ_{n ≤ J} [log n · M(x/n) − (x/n)·m(x/n)] − log(J!)·M(x/(J+1)) − (1 + γ − H_J)·x·m(x/(J+1))`. -/
theorem coarse_telescoping {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    -(1 + Real.eulerMascheroniConstant) * x * mobHarm x +
        ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ ≤ J), (μ k : ℝ) * latticeResidual (x / k) =
      ∑ n ∈ Icc 1 J, (Real.log n * mertensR (x / n) - x / n * mobHarm (x / n)) -
        Real.log (J.factorial : ℝ) * mertensR (x / ((J : ℝ) + 1)) -
          (1 + Real.eulerMascheroniConstant - harmR J) * x * mobHarm (x / ((J : ℝ) + 1)) := by
  induction J with
  | zero =>
    have hempty : (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ ≤ 0) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk'.1
      have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hk'.2) (Nat.floor_le hx)
      have h1 : 1 ≤ ⌊x / k⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hk0).mpr hkx)
      omega
    rw [hempty]
    simp [harmR]
    ring
  | succ J ih =>
    have hsplit : ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ ≤ J + 1),
          (μ k : ℝ) * latticeResidual (x / k) =
        ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ ≤ J), (μ k : ℝ) * latticeResidual (x / k) +
          ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ = J + 1), (μ k : ℝ) * latticeResidual (x / k) := by
      rw [← Finset.sum_union]
      · congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hk, h⟩
          rcases Nat.lt_or_ge ⌊x / (k : ℝ)⌋₊ (J + 1) with h' | h'
          · exact Or.inl ⟨hk, by omega⟩
          · exact Or.inr ⟨hk, by omega⟩
        · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
          · exact ⟨hk, by omega⟩
          · exact ⟨hk, by omega⟩
      · rw [Finset.disjoint_filter]
        intro k _ h1 h2
        omega
    have hblock : ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ = J + 1),
          (μ k : ℝ) * latticeResidual (x / k) =
        Real.log ((J + 1).factorial : ℝ) *
            (mertensR (x / ((J : ℝ) + 1)) - mertensR (x / ((J : ℝ) + 1 + 1))) +
          (1 + Real.eulerMascheroniConstant - harmR (J + 1)) * x *
            (mobHarm (x / ((J : ℝ) + 1)) - mobHarm (x / ((J : ℝ) + 1 + 1))) := by
      have h1 : ∀ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => ⌊x / (k : ℝ)⌋₊ = J + 1),
          (μ k : ℝ) * latticeResidual (x / k) =
            Real.log ((J + 1).factorial : ℝ) * (μ k : ℝ) +
              (1 + Real.eulerMascheroniConstant - harmR (J + 1)) * x * ((μ k : ℝ) / k) := by
        intro k hk
        have hfl := (Finset.mem_filter.mp hk).2
        unfold latticeResidual latticeG
        rw [hfl]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hb1 := block_sum_eq hx (j := J + 1) (by omega) (fun k => (μ k : ℝ))
      have hb2 := block_sum_eq hx (j := J + 1) (by omega) (fun k => (μ k : ℝ) / k)
      push_cast at hb1 hb2
      rw [hb1, hb2]
      rfl
    rw [hsplit, ← add_assoc, ih, hblock, Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ,
      Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hH : harmR (J + 1) = harmR J + 1 / ((J : ℝ) + 1) := by
      unfold harmR
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
    rw [hH]
    push_cast
    ring

/-- **Möbius's conservation law has no error term**: `Σ_{k ≤ x} M(x/k) = 1` for `x ≥ 1`. -/
theorem mertens_conservation {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, mertensR (x / k) = 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl : ∀ k : ℕ, ⌊x / k⌋₊ = ⌊x⌋₊ / k := fun k => Nat.floor_div_natCast x k
  unfold mertensR
  simp_rw [hfl]
  rw [sum_Icc_div_sum ⌊x⌋₊ (fun m => (μ m : ℝ))]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_moebius_mul_floor hN)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

/-- **The harmonic Möbius law has no error term**: `Σ_{k ≤ x} m(x/k)/k = 1` for `x ≥ 1`. -/
theorem mobHarm_conservation {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, mobHarm (x / k) / k = 1 := by
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hfl : ∀ k : ℕ, ⌊x / k⌋₊ = N / k := fun k => Nat.floor_div_natCast x k
  unfold mobHarm
  simp_rw [hfl]
  -- Σ_k (1/k) Σ_{m ≤ N/k} μ(m)/m = Σ_{n ≤ N} (1/n) Σ_{m ∣ n} μ(m)
  have hin : ∀ k ∈ Icc 1 N, (∑ m ∈ Icc 1 (N / k), (μ m : ℝ) / m) / k =
      ∑ n ∈ (Icc 1 N).filter (fun n => k ∣ n), (μ (n / k) : ℝ) / n := by
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [sum_Icc_filter_dvd_eq hk0 N (fun n => (μ (n / k) : ℝ) / n), Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Nat.mul_div_cancel_left m hk0, Nat.cast_mul]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    field_simp
  rw [Finset.sum_congr rfl hin]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcol : ∀ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N, (if k ∣ n then (μ (n / k) : ℝ) / n else 0) =
      if n = 1 then 1 else 0 := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hdiv : (Icc 1 N).filter (fun k => k ∣ n) = n.divisors := by
      ext k
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hn'.2⟩, h⟩
    rw [← Finset.sum_filter, hdiv, ← Finset.sum_div]
    -- Σ_{k ∣ n} μ(n/k) = Σ_{d ∣ n} μ(d) = [n = 1]
    have hsw : ∑ k ∈ n.divisors, (μ (n / k) : ℝ) = ∑ d ∈ n.divisors, (μ d : ℝ) :=
      Nat.sum_div_divisors n (fun d => (μ d : ℝ))
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at h
    have h' : ∑ k ∈ n.divisors, (μ k : ℝ) = if n = 1 then 1 else 0 := by
      rw [ArithmeticFunction.one_apply] at h
      exact_mod_cast h
    rw [hsw, h']
    split_ifs with h1
    · subst h1; simp
    · simp
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Icc 1 N) 1 (fun _ => (1 : ℝ))]
  simp [Finset.mem_Icc, hN]


/-! ### The sawtooth form of the lattice residual -/

/-- The payback residual at the integer `n`: `ρ_n = log n! − n·H_n + (1+γ)·n`. -/
noncomputable def latticeRho (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - n * harmR n + (1 + Real.eulerMascheroniConstant) * n

/-- The slope at the integer `n`: `σ_n = H_n − 1 − γ`. -/
noncomputable def latticeSigma (n : ℕ) : ℝ := harmR n - 1 - Real.eulerMascheroniConstant

/-- **The lattice residual is a sawtooth**: with `n = ⌊y⌋` and `θ = y − n ∈ [0, 1)`,
`r(y) = (ρ_n − σ_n/2) − (θ − ½)·σ_n`: a mean term plus the centred sawtooth `θ − ½` times the slope `σ_n`. -/
theorem latticeResidual_sawtooth (y : ℝ) :
    latticeResidual y = (latticeRho ⌊y⌋₊ - latticeSigma ⌊y⌋₊ / 2) -
      ((y - ⌊y⌋₊) - 1 / 2) * latticeSigma ⌊y⌋₊ := by
  unfold latticeResidual latticeG latticeRho latticeSigma
  ring

/-- **The slope is `log n − 1`**: `log n − 1 < σ_n < log n − 1 + 1/n` for `n ≥ 1`. -/
theorem latticeSigma_bounds {n : ℕ} (hn : n ≠ 0) :
    Real.log n - 1 < latticeSigma n ∧ latticeSigma n < Real.log n - 1 + 1 / n := by
  obtain ⟨h1, h2⟩ := harmR_sub_log_sub_gamma_bounds hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold latticeSigma
  refine ⟨by linarith, ?_⟩
  have : harmR n - Real.log n - Real.eulerMascheroniConstant < 1 / n := by
    rw [lt_div_iff₀ hn']; linarith [mul_comm (n : ℝ) (harmR n - Real.log n - Real.eulerMascheroniConstant)]
  linarith

/-- **The mean term is pinned**: `½ log(2π) − ½ − 1/(2n) < ρ_n − σ_n/2 < 3/2` for `n ≥ 1`. -/
theorem latticeMean_bounds {n : ℕ} (hn : n ≠ 0) :
    1 / 2 * Real.log (2 * Real.pi) - 1 / 2 - 1 / (2 * n) < latticeRho n - latticeSigma n / 2 ∧
      latticeRho n - latticeSigma n / 2 < 3 / 2 := by
  obtain ⟨hr1, hr2⟩ := payback_residual_bounds hn
  obtain ⟨hs1, hs2⟩ := latticeSigma_bounds hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog2n : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn'.ne'
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  have hhalf : 1 / (2 * (n : ℝ)) = 1 / n / 2 := by field_simp
  unfold latticeRho
  rw [hlog2n] at hr1 hr2
  rw [hlog2pi, hhalf]
  constructor <;> linarith


/-! ### Möbius's law at one height -/

lemma sum_Icc_filter_dvd_eq_c {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), f n = ∑ m ∈ Icc 1 (N / d), f (d * m) := by
  symm
  refine Finset.sum_nbij' (fun m => d * m) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have h2 := (Nat.le_div_iff_mul_le hd).mp hm'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
    · nlinarith
    · linarith [mul_comm m d]
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hn'.2
    have hI := Finset.mem_Icc.mp hn'.1
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · show 1 ≤ d * m / d
      rw [Nat.mul_div_cancel_left m hd]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hI
      · exact h0
    · show d * m / d ≤ N / d
      exact Nat.div_le_div_right hI.2
  · intro m _; exact Nat.mul_div_cancel_left m hd
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m _; rfl

/-- **Möbius's zero-residual law at every height**: for every `s ∈ ℂ` and `N ≥ 1`,
`Σ_{k ≤ N} k^{-s} · M_{N/k}(s) = 1` with `M_y(s) = Σ_{m ≤ y} μ(m) m^{-s}`. At height `t` the integer weights `k^{-s}`
carry the integers' walk (desert, rings, plateau), and this law is what the rings balance. -/
theorem moebius_height_law {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ∑ k ∈ Icc 1 N, (k : ℂ) ^ (-s) * ∑ m ∈ Icc 1 (N / k), (μ m : ℂ) * (m : ℂ) ^ (-s) = 1 := by
  -- reindex the pairs (k, m) by n = k·m
  have hin : ∀ k ∈ Icc 1 N, (k : ℂ) ^ (-s) * ∑ m ∈ Icc 1 (N / k), (μ m : ℂ) * (m : ℂ) ^ (-s) =
      ∑ n ∈ (Icc 1 N).filter (fun n => k ∣ n), (μ (n / k) : ℂ) * (n : ℂ) ^ (-s) := by
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [sum_Icc_filter_dvd_eq_c hk0 N (fun n => (μ (n / k) : ℂ) * (n : ℂ) ^ (-s)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Nat.mul_div_cancel_left m hk0, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  rw [Finset.sum_congr rfl hin]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcol : ∀ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N, (if k ∣ n then (μ (n / k) : ℂ) * (n : ℂ) ^ (-s) else 0) =
      if n = 1 then 1 else 0 := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hdiv : (Icc 1 N).filter (fun k => k ∣ n) = n.divisors := by
      ext k
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hn'.2⟩, h⟩
    rw [← Finset.sum_filter, hdiv, ← Finset.sum_mul]
    have hsw : ∑ k ∈ n.divisors, (μ (n / k) : ℂ) = ∑ d ∈ n.divisors, (μ d : ℂ) :=
      Nat.sum_div_divisors n (fun d => (μ d : ℂ))
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at h
    have h' : ∑ k ∈ n.divisors, (μ k : ℂ) = if n = 1 then 1 else 0 := by
      rw [ArithmeticFunction.one_apply] at h
      exact_mod_cast h
    rw [hsw, h']
    split_ifs with h1
    · subst h1; simp
    · simp
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Icc 1 N) 1 (fun _ => (1 : ℂ))]
  simp [Finset.mem_Icc, hN]

end Generations
