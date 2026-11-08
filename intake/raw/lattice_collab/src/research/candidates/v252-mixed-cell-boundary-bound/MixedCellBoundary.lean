import Mathlib
import MixedCellIdentities
import Generations

/-!
V252 (P-MC2): the explicit mixed-cell boundary bound.

For `σ = Re s > 0`, `s ≠ 1`, `M ≥ 1` and `Y ≥ 2 M`, the compensated twisted sum
`S = Σ_{k ∈ Icc 1 ⌊Y⌋₊} (Λ k - 1) k^(-s)` minus the cell residual `V251.R M Y s`
differs from the boundary constant `CM M s` by at most `Y^(-σ) · env M s`.

* `pp_tail`: the non-coprime prime-power part `V251.PP` against
  `Σ_{p ∣ M} log p / (p^s - 1)` (finite geometric tails; `Y ≥ 1`).
* `wheel_bound`: the density boundary term `V251.B` against
  `ζ(s) · ((M/φ M) Π_{p ∣ M} (1 - p^(-s)) - 1)`, via the Möbius lattice
  identity `V251.U_eq_moebius` and the corpus lattice lemma
  `Generations.norm_zeta_sub_lattice_le`
  (formal/legacy/Generations/Generations.lean:11353).
* `mixedCell_boundary_bound`: the sum of both, by `V251.mixedCell_split`.

The constant is linear in `‖s‖` (inherited from the lattice lemma). This is an
explicit estimate on these finite objects only: no RH node, nothing about zeros,
no signed bound, no RH implication.
-/

noncomputable section

open Finset

namespace DesertTargetAudit.V252

/-- The boundary constant `C_M(s) = Σ_{p ∣ M} log p / (p^s - 1)
+ ζ(s) ((M / φ M) Π_{p ∣ M} (1 - p^(-s)) - 1)`. -/
def CM (M : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ M.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) +
    riemannZeta s * ((M : ℂ) / (Nat.totient M : ℂ) *
      ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s)) - 1)

/-- The envelope `2^σ (1 + ‖s‖ (1 + 1/σ)) ((M / φ M) 2^ω(M) + 1)
+ Σ_{p ∣ M} log p / (1 - p^(-σ))`. -/
def env (M : ℕ) (s : ℂ) : ℝ :=
  (2 : ℝ) ^ s.re * (1 + ‖s‖ * (1 + 1 / s.re)) *
      ((M : ℝ) / (Nat.totient M : ℝ) * 2 ^ M.primeFactors.card + 1) +
    ∑ p ∈ M.primeFactors, Real.log p / (1 - (p : ℝ) ^ (-s.re))

/-! ### Prime-power part -/

/-- Finite geometric sum over `Icc 1 A`. -/
theorem geom_sum_Icc_mul (x : ℂ) (A : ℕ) :
    (∑ a ∈ Icc 1 A, x ^ a) * (1 - x) = x - x ^ (A + 1) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

/-- `(p^a)^(-s) = (p^(-s))^a` for natural `p`, `a`. -/
theorem natCast_pow_cpow (p a : ℕ) (s : ℂ) :
    ((p ^ a : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ a := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- Algebraic tail of the truncated geometric series:
`Σ_{a=1}^{A} c x^a - c / (x⁻¹ - 1) = -(c x^(A+1) / (1 - x))`. -/
theorem geom_tail_eq {x : ℂ} (hx0 : x ≠ 0) (h1x : 1 - x ≠ 0) (c : ℂ) (A : ℕ) :
    ∑ a ∈ Icc 1 A, c * x ^ a - c / (x⁻¹ - 1) = -(c * x ^ (A + 1) / (1 - x)) := by
  rw [← Finset.mul_sum, eq_div_of_mul_eq h1x (geom_sum_Icc_mul x A)]
  have hinv : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [hinv]
  field_simp
  ring

/-- One prime of the prime-power tail. -/
theorem pp_prime_term (s : ℂ) (hσ : 0 < s.re) {p : ℕ} (hp : p.Prime) (Y : ℝ) (hY : 1 ≤ Y) :
    ‖∑ a ∈ Icc 1 (Nat.log p ⌊Y⌋₊), (Real.log p : ℂ) * ((p ^ a : ℕ) : ℂ) ^ (-s) -
        (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)‖ ≤
      Y ^ (-s.re) * (Real.log p / (1 - (p : ℝ) ^ (-s.re))) := by
  have hp0 : 0 < p := hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hY0 : 0 < Y := by linarith
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hxn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re]
  have hq1 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hq0 : 0 < (p : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by linarith) _
  have hx0 : (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hxn
    linarith
  have h1x : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have h' : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
    rw [h', norm_one] at hxn
    linarith
  have hps : (p : ℂ) ^ s = ((p : ℂ) ^ (-s))⁻¹ := by rw [Complex.cpow_neg, inv_inv]
  have hsum : ∑ a ∈ Icc 1 (Nat.log p ⌊Y⌋₊), (Real.log p : ℂ) * ((p ^ a : ℕ) : ℂ) ^ (-s) =
      ∑ a ∈ Icc 1 (Nat.log p ⌊Y⌋₊), (Real.log p : ℂ) * ((p : ℂ) ^ (-s)) ^ a :=
    Finset.sum_congr rfl (fun a _ => by rw [natCast_pow_cpow])
  rw [hsum, hps, geom_tail_eq hx0 h1x]
  -- `p^(A+1) > ⌊Y⌋₊`, hence `p^(A+1) > Y`.
  have hYp : Y ≤ (p : ℝ) ^ (Nat.log p ⌊Y⌋₊ + 1) := by
    have h1 := Nat.lt_pow_succ_log_self hp.one_lt ⌊Y⌋₊
    have h2 : ⌊Y⌋₊ + 1 ≤ p ^ (Nat.log p ⌊Y⌋₊ + 1) := h1
    have h3 : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) ^ (Nat.log p ⌊Y⌋₊ + 1) := by exact_mod_cast h2
    linarith [Nat.lt_floor_add_one Y]
  have hnum : ‖(p : ℂ) ^ (-s)‖ ^ (Nat.log p ⌊Y⌋₊ + 1) ≤ Y ^ (-s.re) := by
    rw [hxn, Real.rpow_pow_comm (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos hY0 hYp (by linarith)
  have hden : 1 - (p : ℝ) ^ (-s.re) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rwa [norm_one, hxn] at h
  rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hL]
  calc Real.log p * ‖(p : ℂ) ^ (-s)‖ ^ (Nat.log p ⌊Y⌋₊ + 1) / ‖1 - (p : ℂ) ^ (-s)‖
      ≤ Real.log p * Y ^ (-s.re) / (1 - (p : ℝ) ^ (-s.re)) :=
        div_le_div₀ (mul_nonneg hL (Real.rpow_nonneg hY0.le _))
          (mul_le_mul_of_nonneg_left hnum hL) (by linarith) hden
    _ = Y ^ (-s.re) * (Real.log p / (1 - (p : ℝ) ^ (-s.re))) := by ring

/-- **Prime-power tail.** For `M ≥ 1`, `Y ≥ 1`, `0 < Re s`. -/
theorem pp_tail (s : ℂ) (hσ : 0 < s.re) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) (hY : 1 ≤ Y) :
    ‖V251.PP M Y s - ∑ p ∈ M.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)‖ ≤
      Y ^ (-s.re) * ∑ p ∈ M.primeFactors, Real.log p / (1 - (p : ℝ) ^ (-s.re)) := by
  rw [V251.PP_eq_primePowers s M hM Y, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  exact pp_prime_term s hσ (Nat.prime_of_mem_primeFactors hp) Y hY

/-! ### Wheel part -/

/-- `(∏_{p ∈ T} p)^z = ∏_{p ∈ T} p^z` for natural `p`. -/
theorem natCast_prod_cpow (T : Finset ℕ) (z : ℂ) :
    (((∏ p ∈ T, p : ℕ)) : ℂ) ^ z = ∏ p ∈ T, (p : ℂ) ^ z := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- `Σ_{d ∣ M} μ(d) d^z = Π_{p ∣ M} (1 - p^z)` for `M ≠ 0`. -/
theorem sum_moebius_cpow_eq_prod {M : ℕ} (hM : M ≠ 0) (z : ℂ) :
    ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ z =
      ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ z) := by
  have hre := V251.sum_divisors_moebius_eq_sum_powerset hM (fun d => (d : ℂ) ^ z)
  simp only at hre
  rw [hre]
  have h := Finset.prod_add (fun p : ℕ => -((p : ℂ) ^ z)) (fun _ => (1 : ℂ)) M.primeFactors
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at h
  rw [show (∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ z)) =
      ∏ p ∈ M.primeFactors, (-((p : ℂ) ^ z) + 1) from
    Finset.prod_congr rfl (fun _ _ => by ring), h]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [natCast_prod_cpow]

/-- **R3.** `φ(M) / M = Σ_{d ∣ M} μ(d) / d` for `M ≥ 1`. -/
theorem totient_div_eq_sum_moebius_div {M : ℕ} (hM : 1 ≤ M) :
    (Nat.totient M : ℂ) / (M : ℂ) =
      ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have h := sum_moebius_cpow_eq_prod (by omega : M ≠ 0) (-1)
  simp only [Complex.cpow_neg_one] at h
  have hφ := congrArg (fun q : ℚ => (q : ℂ)) (Nat.totient_eq_mul_prod_factors M)
  push_cast at hφ
  rw [show (∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) =
      ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ)⁻¹ from
    Finset.sum_congr rfl (fun _ _ => div_eq_mul_inv _ _), h, hφ]
  field_simp

/-- The `d`-th wheel error: the mean-value remainder `(⌊Y/d⌋₊^(1-s) - (Y/d)^(1-s)) / (s - 1)`
plus the lattice remainder at `N = ⌊Y/d⌋₊`, scaled by `d^(-s)`. -/
def wheelErr (Y : ℝ) (s : ℂ) (d : ℕ) : ℂ :=
  (d : ℂ) ^ (-s) *
    ((((⌊Y / d⌋₊ : ℕ) : ℂ) ^ (1 - s) - ((Y / d : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      (riemannZeta s - Generations.latticeSum ⌊Y / d⌋₊ s -
        ((⌊Y / d⌋₊ : ℕ) : ℂ) ^ (1 - s) / (s - 1)))

/-- `d^(-s) (Y/d)^(1-s) = Y^(1-s) / d` for positive reals. -/
theorem cpow_mul_div_cpow {d : ℕ} (hd : 1 ≤ d) {Y : ℝ} (hY : 0 ≤ Y) (s : ℂ) :
    (d : ℂ) ^ (-s) * ((Y / d : ℝ) : ℂ) ^ (1 - s) = (Y : ℂ) ^ (1 - s) * (d : ℂ)⁻¹ := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsplit : (Y : ℂ) = ((d : ℝ) : ℂ) * ((Y / d : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hmul : (Y : ℂ) ^ (1 - s) = ((d : ℝ) : ℂ) ^ (1 - s) * ((Y / d : ℝ) : ℂ) ^ (1 - s) := by
    rw [hsplit, Complex.mul_cpow_ofReal_nonneg hdR.le (div_nonneg hY hdR.le)]
  have hd1 : (d : ℂ) ^ (1 - s) = (d : ℂ) ^ (-s) * (d : ℂ) := by
    rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hd0, Complex.cpow_one]
  rw [hmul, Complex.ofReal_natCast, hd1]
  field_simp

/-- Exact decomposition of one Möbius lattice term. -/
theorem wheel_term_eq {d : ℕ} (hd : 1 ≤ d) {Y : ℝ} (hY : 0 ≤ Y) (s : ℂ) :
    (d : ℂ) ^ (-s) * Generations.latticeSum ⌊Y / d⌋₊ s =
      (d : ℂ) ^ (-s) * riemannZeta s - (Y : ℂ) ^ (1 - s) / (s - 1) * (d : ℂ)⁻¹ -
        wheelErr Y s d := by
  have h := cpow_mul_div_cpow hd hY s
  rw [wheelErr]
  linear_combination (-1 / (s - 1)) * h

/-- Mean-value step: `‖N^(1-s) - X^(1-s)‖ ≤ ‖1 - s‖ N^(-σ)` for `1 ≤ N ≤ X < N + 1`. -/
theorem norm_cpow_sub_le (s : ℂ) (hσ : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) {X : ℝ}
    (hNX : (N : ℝ) ≤ X) (hXN : X < N + 1) :
    ‖(N : ℂ) ^ (1 - s) - (X : ℂ) ^ (1 - s)‖ ≤ ‖1 - s‖ * (N : ℝ) ^ (-s.re) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hderiv : ∀ y ∈ Set.Icc (N : ℝ) X, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (1 - s))
      ((1 - s) * (y : ℂ) ^ (1 - s - 1)) (Set.Icc (N : ℝ) X) y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hy0)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico (N : ℝ) X,
      ‖(1 - s) * (y : ℂ) ^ (1 - s - 1)‖ ≤ ‖1 - s‖ * (N : ℝ) ^ (-s.re) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (1 - s - 1).re = -s.re := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by linarith)) (norm_nonneg _)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound X ⟨hNX, le_rfl⟩
  simp only [Complex.ofReal_natCast] at hmv
  rw [norm_sub_rev]
  calc ‖(X : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)‖
      ≤ ‖1 - s‖ * (N : ℝ) ^ (-s.re) * (X - N) := hmv
    _ ≤ ‖1 - s‖ * (N : ℝ) ^ (-s.re) * 1 := by
        gcongr
        linarith
    _ = ‖1 - s‖ * (N : ℝ) ^ (-s.re) := mul_one _

/-- Bound on one wheel error for `d ≥ 1`, `2 d ≤ Y`. -/
theorem norm_wheelErr_le (s : ℂ) (hσ : 0 < s.re) (hs1 : s ≠ 1) {d : ℕ} (hd : 1 ≤ d) {Y : ℝ}
    (hY : 2 * (d : ℝ) ≤ Y) :
    ‖wheelErr Y s d‖ ≤ 2 ^ s.re * (1 + ‖s‖ * (1 + 1 / s.re)) * Y ^ (-s.re) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hY0 : 0 < Y := by linarith
  have hX2 : 2 ≤ Y / d := by rw [le_div_iff₀ hd0]; linarith
  have hN1 : 1 ≤ ⌊Y / d⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNR : (1 : ℝ) ≤ (⌊Y / d⌋₊ : ℝ) := by exact_mod_cast hN1
  have hNX : ((⌊Y / d⌋₊ : ℕ) : ℝ) ≤ Y / d := Nat.floor_le (by linarith)
  have hXN : Y / d < ((⌊Y / d⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : 0 ≤ ‖s‖ * (1 + 1 / s.re) :=
    mul_nonneg (norm_nonneg _) (by have := one_div_pos.mpr hσ; linarith)
  have hNpos : 0 ≤ ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) := Real.rpow_nonneg (by linarith) _
  -- mean-value part, using `‖1 - s‖ = ‖s - 1‖` (R4)
  have hΔ := norm_cpow_sub_le s hσ hN1 hNX hXN
  rw [norm_sub_rev (1 : ℂ) s] at hΔ
  have hs1' : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hdiv : ‖((((⌊Y / d⌋₊ : ℕ) : ℂ)) ^ (1 - s) - ((Y / d : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤
      ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) := by
    rw [norm_div, div_le_iff₀ hs1']
    linarith [mul_comm ‖s - 1‖ (((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re))]
  -- lattice part
  have hE := Generations.norm_zeta_sub_lattice_le hN1 hσ hs1
  have hE' : ‖riemannZeta s - Generations.latticeSum ⌊Y / d⌋₊ s -
      ((⌊Y / d⌋₊ : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      ‖s‖ * (1 + 1 / s.re) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) := by
    refine hE.trans ?_
    have h1 : ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-(s.re + 1)) ≤ ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    calc ‖s‖ * (((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-(s.re + 1)) + ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) / s.re)
        ≤ ‖s‖ * (((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) + ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) / s.re) := by
          gcongr
      _ = ‖s‖ * (1 + 1 / s.re) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) := by ring
  -- `d ⌊Y/d⌋₊ ≥ Y / 2`
  have hdN : Y / 2 ≤ (d : ℝ) * ((⌊Y / d⌋₊ : ℕ) : ℝ) := by
    have h1 : (d : ℝ) * (Y / d - 1) ≤ (d : ℝ) * ((⌊Y / d⌋₊ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0.le
    have h2 : (d : ℝ) * (Y / d) = Y := by field_simp
    nlinarith
  have hpow : (d : ℝ) ^ (-s.re) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) ≤ 2 ^ s.re * Y ^ (-s.re) := by
    rw [← Real.mul_rpow hd0.le (by linarith)]
    calc ((d : ℝ) * ((⌊Y / d⌋₊ : ℕ) : ℝ)) ^ (-s.re) ≤ (Y / 2) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hdN (by linarith)
      _ = 2 ^ s.re * Y ^ (-s.re) := by
          rw [Real.div_rpow hY0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
  have hdn : ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have hsum : ‖((((⌊Y / d⌋₊ : ℕ) : ℂ)) ^ (1 - s) - ((Y / d : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      (riemannZeta s - Generations.latticeSum ⌊Y / d⌋₊ s -
        ((⌊Y / d⌋₊ : ℕ) : ℂ) ^ (1 - s) / (s - 1))‖ ≤
      (1 + ‖s‖ * (1 + 1 / s.re)) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) := by
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) +
          ‖s‖ * (1 + 1 / s.re) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re) := add_le_add hdiv hE'
      _ = _ := by ring
  rw [wheelErr, norm_mul, hdn]
  calc (d : ℝ) ^ (-s.re) * ‖_‖
      ≤ (d : ℝ) ^ (-s.re) * ((1 + ‖s‖ * (1 + 1 / s.re)) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re)) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hd0.le _)
    _ = (1 + ‖s‖ * (1 + 1 / s.re)) *
          ((d : ℝ) ^ (-s.re) * ((⌊Y / d⌋₊ : ℕ) : ℝ) ^ (-s.re)) := by ring
    _ ≤ (1 + ‖s‖ * (1 + 1 / s.re)) * (2 ^ s.re * Y ^ (-s.re)) :=
        mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = 2 ^ s.re * (1 + ‖s‖ * (1 + 1 / s.re)) * Y ^ (-s.re) := by ring

/-- `B - CM^ζ` is the `d = 1` wheel error minus the Möbius-weighted wheel errors. -/
theorem B_sub_eq (s : ℂ) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ) (hY : 0 ≤ Y) :
    V251.B M Y s - riemannZeta s * ((M : ℂ) / (Nat.totient M : ℂ) *
        ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s)) - 1) =
      wheelErr Y s 1 - (M : ℂ) / (Nat.totient M : ℂ) *
        ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * wheelErr Y s d := by
  have hM0 : M ≠ 0 := by omega
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
  have hφC : (Nat.totient M : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < M)).ne'
  have hMφ : (M : ℂ) / (Nat.totient M : ℂ) * ((Nat.totient M : ℂ) / (M : ℂ)) = 1 := by
    field_simp
  -- the Möbius lattice form of `U`
  have hU : V251.U M Y s = riemannZeta s * ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s)) -
      (Y : ℂ) ^ (1 - s) / (s - 1) * ((Nat.totient M : ℂ) / (M : ℂ)) -
      ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * wheelErr Y s d := by
    rw [V251.U_eq_moebius s M hM Y, ← sum_moebius_cpow_eq_prod hM0,
      totient_div_eq_sum_moebius_div hM, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have h := wheel_term_eq hd1 hY s
    rw [mul_assoc]
    change (ArithmeticFunction.moebius d : ℂ) *
        ((d : ℂ) ^ (-s) * Generations.latticeSum ⌊Y / d⌋₊ s) = _
    rw [h]
    ring
  -- the full lattice sum is the `d = 1` term
  have h1 := wheel_term_eq (d := 1) le_rfl hY s
  simp only [Nat.cast_one, Complex.one_cpow, one_mul, div_one, inv_one, mul_one] at h1
  have hS : ∑ k ∈ Icc 1 ⌊Y⌋₊, V251.w s k = Generations.latticeSum ⌊Y⌋₊ s := rfl
  rw [V251.B, hU, hS, h1]
  linear_combination (-((Y : ℂ) ^ (1 - s) / (s - 1))) * hMφ

/-- **Wheel bound.** For `M ≥ 1`, `Y ≥ 2 M`, `0 < Re s`, `s ≠ 1`. -/
theorem wheel_bound (s : ℂ) (hσ : 0 < s.re) (hs1 : s ≠ 1) (M : ℕ) (hM : 1 ≤ M) (Y : ℝ)
    (hY : 2 * (M : ℝ) ≤ Y) :
    ‖V251.B M Y s - riemannZeta s * ((M : ℂ) / (Nat.totient M : ℂ) *
        ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s)) - 1)‖ ≤
      Y ^ (-s.re) * (2 ^ s.re * (1 + ‖s‖ * (1 + 1 / s.re)) *
        ((M : ℝ) / (Nat.totient M : ℝ) * 2 ^ M.primeFactors.card + 1)) := by
  have hM0 : M ≠ 0 := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hY0 : 0 ≤ Y := by linarith
  set K : ℝ := 2 ^ s.re * (1 + ‖s‖ * (1 + 1 / s.re)) * Y ^ (-s.re) with hKdef
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (norm_wheelErr_le s hσ hs1 le_rfl
    (by push_cast; linarith))
  -- every divisor-indexed error is bounded by `K`
  have hT : ∀ T ∈ M.primeFactors.powerset, ‖(-1 : ℂ) ^ T.card * wheelErr Y s (∏ p ∈ T, p)‖ ≤ K := by
    intro T hT
    have hTS : T ⊆ M.primeFactors := Finset.mem_powerset.mp hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hTS hp)
    have hdvd : ∏ p ∈ T, p ∣ M :=
      Finset.prod_primes_dvd M (fun p hp => (hTp p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hTS hp))
    have hpos : 1 ≤ ∏ p ∈ T, p := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_wheelErr_le s hσ hs1 hpos (by linarith)
  have hsum : ‖∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * wheelErr Y s d‖ ≤
      2 ^ M.primeFactors.card * K := by
    rw [V251.sum_divisors_moebius_eq_sum_powerset hM0 (wheelErr Y s)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ K hT).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    exact le_rfl
  have h1 : ‖wheelErr Y s 1‖ ≤ K := norm_wheelErr_le s hσ hs1 le_rfl (by push_cast; linarith)
  have hnMφ : ‖(M : ℂ) / (Nat.totient M : ℂ)‖ = (M : ℝ) / (Nat.totient M : ℝ) := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hMφ0 : 0 ≤ (M : ℝ) / (Nat.totient M : ℝ) := by positivity
  rw [B_sub_eq s M hM Y hY0]
  calc ‖wheelErr Y s 1 - (M : ℂ) / (Nat.totient M : ℂ) *
        ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * wheelErr Y s d‖
      ≤ ‖wheelErr Y s 1‖ + ‖(M : ℂ) / (Nat.totient M : ℂ) *
        ∑ d ∈ M.divisors, (ArithmeticFunction.moebius d : ℂ) * wheelErr Y s d‖ :=
        norm_sub_le _ _
    _ ≤ K + (M : ℝ) / (Nat.totient M : ℝ) * (2 ^ M.primeFactors.card * K) := by
        rw [norm_mul, hnMφ]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left hsum hMφ0)
    _ = Y ^ (-s.re) * (2 ^ s.re * (1 + ‖s‖ * (1 + 1 / s.re)) *
        ((M : ℝ) / (Nat.totient M : ℝ) * 2 ^ M.primeFactors.card + 1)) := by
        rw [hKdef]
        ring

/-! ### Main bound -/

/-- **P-MC2.** For `0 < Re s`, `s ≠ 1`, `M ≥ 1`, `Y ≥ 2 M`:
`‖Σ_{k ∈ Icc 1 ⌊Y⌋₊} (Λ k - 1) k^(-s) - R_M(Y) - C_M(s)‖ ≤ Y^(-σ) env_M(s)`. -/
theorem mixedCell_boundary_bound (s : ℂ) (hσ : 0 < s.re) (hs1 : s ≠ 1) (M : ℕ) (hM : 1 ≤ M)
    (Y : ℝ) (hY : 2 * (M : ℝ) ≤ Y) :
    ‖∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, ((ArithmeticFunction.vonMangoldt k : ℂ) - 1) * V251.w s k -
        V251.R M Y s - CM M s‖ ≤ Y ^ (-s.re) * env M s := by
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rw [V251.mixedCell_split s M hM Y]
  have h1 := pp_tail s hσ M hM Y hY1
  have h2 := wheel_bound s hσ hs1 M hM Y hY
  have heq : V251.R M Y s + V251.PP M Y s + V251.B M Y s - V251.R M Y s - CM M s =
      (V251.B M Y s - riemannZeta s * ((M : ℂ) / (Nat.totient M : ℂ) *
          ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-s)) - 1)) +
        (V251.PP M Y s - ∑ p ∈ M.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)) := by
    rw [CM]
    ring
  rw [heq, env, mul_add]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

end DesertTargetAudit.V252
