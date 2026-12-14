import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# The shtuka's Hecke harmonics are Lucas sequences; the boost invariant is a norm equation

Tom, 2026-12-14: "I think we'll find fibonachi, lacus numbers and diophonatine here", then "Yes, build it". Direction:
one number theory on the shtuka, stated at every prime `q` (or for general `P`, `Q`), with no level; fixed numbers appear
only as checks.

Gluing `k` times at one prime is Hecke's recursion `a_{k+2} = λ a_{k+1} − q a_k` (`RH.BoostRotation.heckePow`). That is
the recursion of the **Lucas sequences** `U_n(P, Q)`, `V_n(P, Q)` (Lucas 1878) at `P = λ`, `Q = q`:

* **the harmonics are Lucas sequences** (`heckePow_eq_lucasU`): `a_k = U_{k+1}(λ, q)`; over the two roots `α, β` of
  `X² − λX + q` (the Satake parameters) `U_{k+1} = Σ_j αʲ β^{k−j}` and the power sums are `αᵏ + βᵏ = V_k(λ, q)`
  (`lucasU_eq_sum_of_roots`, `lucasV_eq_of_roots`); the vacuum `λ = q + 1` gives `U_{k+1} = 1 + q + ⋯ + q^k`
  (`lucasU_vacuum`), the Mersenne numbers at `q = 2` (`lucasU_mersenne`); Fibonacci is `U(1, −1)` (`lucasU_fib`), Lucas
  is `V(1, −1)` (`lucas`);
* **Binet in boost form** (`lucasU_boost`, `lucasV_boost`, `lucasU_rotation`, `lucasV_rotation`): at `λ = 2√q cosh ξ`,
  `U_{k+1} sinh ξ = √q^k sinh((k + 1)ξ)` and `V_k = 2√q^k cosh kξ`; at `λ = 2√q cos θ` the same with `sin`, `cos`;
* **the boost invariant is a norm equation** (`lucas_norm`): `V_k² − (P² − 4Q) U_k² = 4Q^k` for all `P, Q, k`, which is
  `N(ωᵏ) = Qᵏ` for the Frobenius root `ω` of `X² − PX + Q` in `R[ω]` (`norm_omega_pow`, `trace_omega_pow`,
  `norm_equation`). At `λ = 2√q cosh ξ` it is `cosh² − sinh² = 1`: `D = (2√q sinh ξ)²` and
  `(V_k, √D U_k) = 2√q^k (cosh kξ, sinh kξ)` (`boost_pair`); at `λ = 2√q cos θ` it is `cos² + sin² = 1`
  (`rotation_pair`). The golden boost (`P = 1`, `Q = −1`) is Pell's `L_n² − 5F_n² = 4(−1)ⁿ`
  (`lucas_sq_sub_five_fib_sq`), and at rapidity `log φ` the pair `(2 cosh, 2 sinh)` is `(L_n, √5 F_n)` or `(√5 F_n, L_n)`
  by the parity of `n` (`golden_boost_even`, `golden_boost_odd`); the thesis's orbit-a power sums
  `(1/φ)^k + (−φ)^k = (−1)^k L_k` are `V_k(−1, −1)` (`golden_orbit_power_sums`). Matter under Ramanujan (`λ² < 4q`) is a
  representation by the positive definite form `x² + |D| y²`, `D = λ² − 4q` (`matter_norm`, `matter_norm_pos`);
* **the trace formula counts solutions** (`normSolutions_eq_image`, `eichler_index_sum`): the index `s² ≤ 4n` of Eichler's
  sum `Σ_s H(4n − s²)` (`RH.CMCorners.traceRange`) is in bijection with the integer solutions `(s, D)` of `s² + D = 4n`,
  `D ≥ 0`; `D = 0` occurs exactly when `n` is a square (`exists_zero_disc_iff`); the `k`-th power of a Frobenius of trace
  `λ` at `q` is the solution `(V_k, |D| U_k²)` at `n = qᵏ` (`frobenius_mem_normSolutions`);
* **divisibility** (`lucasU_dvd_mul`, `isDvdSequence_lucasU`, `lucasU_gcd`, `isStrongDvdSequence_lucasU`): `U_m ∣ U_{mk}`,
  and `gcd(U_m, U_n) = |U_{gcd(m, n)}|` when `P, Q` are coprime (at `P = 1`, `Q = −1` this gives back Mathlib's
  `Nat.fib_gcd`, `fib_gcd_of_lucas`); on the photon ladder `(q^m − 1)/(q − 1)` divides
  `(q^{mk} − 1)/(q − 1)` (`ladder_dvd`, `ladder_dvd_div`) and the ladder is a strong divisibility sequence at every `q`
  (`ladder_gcd`). The shtuka's photon count is a product of the two Lucas sequences of the vacuum:
  `photonCount (2m + 2) p = (1 + p + ⋯ + p^m)(p^m + 1) = U_{m+1} V_m` (`lucasU_mul_lucasV`, `photonCount_factor`);
* **Ramanujan–Nagell** (`nagell_type`, `ramanujan_nagell_of_unit`, `nagell_units`, `ramanujan_nagell_five`): whenever
  `U_n(P, Q) = ±1`, `V_n² + (4Q − P²) = 4Qⁿ`; at `q = 2`, `λ = 1` (`D = −7`) `U_n = ±1` at `n = 1, 2, 3, 5, 13`, giving
  `x² + 7 = 2^m` at `(x, m) = (1, 3), (3, 4), (5, 5), (11, 7), (181, 15)`.

**Cited, not proved here**: that these five are all the solutions of `x² + 7 = 2^m` (Nagell 1948), and the converse
reduction (every solution comes from a `U_n(1, 2) = ±1`, through unique factorisation in `ℤ[(1 + √−7)/2]`); the
primitive-divisor theorems (Carmichael 1913 for real roots, Bilu–Hanrot–Voutier 2001 for every `n > 30`), which make the
`|U_n| = 1` sets finite; every result on the Goormaghtigh equation. The numerical checks are in the receipt
`compute/receipts/2026-12-14_lucas_diophantine`.

Mathlib and the tree only (`RH.BoostRotation`, `RH.ShtukaFamily`, `RH.CMCorners`); written fresh. Pin: rh-lean's
(Lean v4.33.1, Mathlib `0df444a`).
-/

set_option autoImplicit false

namespace RH.LucasDiophantine

open Finset

/-! ## 1. Lucas sequences -/

section Lucas

variable {R : Type*} [CommRing R]

/-- **The Lucas sequence `U_n(P, Q)`**: `U₀ = 0`, `U₁ = 1`, `U_{n+2} = P U_{n+1} − Q U_n`. -/
def lucasU (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- **The companion Lucas sequence `V_n(P, Q)`**: `V₀ = 2`, `V₁ = P`, `V_{n+2} = P V_{n+1} − Q V_n`. -/
def lucasV (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

variable (P Q : R)

@[simp] theorem lucasU_zero : lucasU P Q 0 = 0 := rfl

@[simp] theorem lucasU_one : lucasU P Q 1 = 1 := rfl

theorem lucasU_add_two (n : ℕ) : lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl

@[simp] theorem lucasU_two : lucasU P Q 2 = P := by
  show P * lucasU P Q 1 - Q * lucasU P Q 0 = P
  simp

@[simp] theorem lucasV_zero : lucasV P Q 0 = 2 := rfl

@[simp] theorem lucasV_one : lucasV P Q 1 = P := rfl

theorem lucasV_add_two (n : ℕ) : lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl

/-- Ring maps carry Lucas sequences to Lucas sequences. -/
theorem map_lucasU {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (lucasU P Q n) = lucasU (f P) (f Q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    rw [lucasU_add_two P Q n, lucasU_add_two (f P) (f Q) n, map_sub, map_mul, map_mul, h1, h2]

theorem map_lucasV {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (lucasV P Q n) = lucasV (f P) (f Q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using map_ofNat f 2
  | one => simp
  | more n h1 h2 =>
    rw [lucasV_add_two P Q n, lucasV_add_two (f P) (f Q) n, map_sub, map_mul, map_mul, h1, h2]

/-- `V_n = 2U_{n+1} − P U_n`. -/
theorem lucasV_eq (n : ℕ) : lucasV P Q n = 2 * lucasU P Q (n + 1) - P * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 : ℕ) + 1 = 2 from rfl, lucasU_two, lucasV_one, lucasU_one]
    ring
  | more n h1 h2 =>
    have h2' : lucasV P Q (n + 1) = 2 * lucasU P Q (n + 2) - P * lucasU P Q (n + 1) := h2
    have e3 : lucasU P Q (n + 2 + 1) = P * lucasU P Q (n + 2) - Q * lucasU P Q (n + 1) :=
      lucasU_add_two P Q (n + 1)
    have e2 : lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := lucasU_add_two P Q n
    rw [lucasV_add_two P Q n, h1, h2', e3]
    linear_combination P * e2

/-- **Cassini's identity**: `U_{n+1}² − P U_{n+1} U_n + Q U_n² = Qⁿ`. -/
theorem lucasU_cassini (n : ℕ) :
    lucasU P Q (n + 1) ^ 2 - P * lucasU P Q (n + 1) * lucasU P Q n + Q * lucasU P Q n ^ 2 = Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : lucasU P Q (n + 1 + 1) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := lucasU_add_two P Q n
    rw [e, pow_succ]
    linear_combination Q * ih

/-- **The boost invariant, for all `P, Q, n`**: `V_n² − (P² − 4Q) U_n² = 4Qⁿ`. -/
theorem lucas_norm (n : ℕ) : lucasV P Q n ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q n ^ 2 = 4 * Q ^ n := by
  rw [lucasV_eq]
  linear_combination 4 * lucasU_cassini P Q n

/-- **The addition formula**: `U_{m+n+1} = U_{m+1} U_{n+1} − Q U_m U_n`. -/
theorem lucasU_add (m n : ℕ) :
    lucasU P Q (m + n + 1) = lucasU P Q (m + 1) * lucasU P Q (n + 1) - Q * lucasU P Q m * lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show m + 1 + 1 = m + 2 from rfl, lucasU_add_two P Q m, show (1 : ℕ) + 1 = 2 from rfl, lucasU_two,
      lucasU_one]
    ring
  | more n h1 h2 =>
    have h2' : lucasU P Q (m + (n + 1) + 1) =
        lucasU P Q (m + 1) * lucasU P Q (n + 2) - Q * lucasU P Q m * lucasU P Q (n + 1) := h2
    have e1 : lucasU P Q (m + (n + 2) + 1) =
        P * lucasU P Q (m + (n + 1) + 1) - Q * lucasU P Q (m + n + 1) := lucasU_add_two P Q (m + n + 1)
    have e2 : lucasU P Q (n + 2 + 1) = P * lucasU P Q (n + 2) - Q * lucasU P Q (n + 1) :=
      lucasU_add_two P Q (n + 1)
    have e3 : lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := lucasU_add_two P Q n
    linear_combination e1 + P * h2' - Q * h1 - lucasU P Q (m + 1) * e2 + Q * lucasU P Q m * e3

/-- **`U_{m+1} V_m = U_{2m+1} + Q^m`.** -/
theorem lucasU_mul_lucasV (m : ℕ) : lucasU P Q (m + 1) * lucasV P Q m = lucasU P Q (2 * m + 1) + Q ^ m := by
  rw [show 2 * m + 1 = m + m + 1 by ring, lucasU_add, lucasV_eq]
  linear_combination lucasU_cassini P Q m

/-! ### Divisibility -/

/-- **Lucas sequences are divisibility sequences**: `U_m ∣ U_{mk}`, for every commutative ring. -/
theorem lucasU_dvd_mul (m k : ℕ) : lucasU P Q m ∣ lucasU P Q (m * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases m with _ | m
    · simp
    · rw [show (m + 1) * (k + 1) = (m + 1) * k + m + 1 by ring, lucasU_add P Q ((m + 1) * k) m]
      exact dvd_sub (dvd_mul_left _ _) ((ih.mul_left Q).mul_right _)

theorem isDvdSequence_lucasU : IsDvdSequence (lucasU P Q) := by
  rintro a b ⟨k, rfl⟩
  exact lucasU_dvd_mul P Q a k

/-! ### The two roots: Satake parameters and power sums -/

section Roots

variable {P Q} {α β : R}

/-- `U_{n+1} = α U_n + βⁿ` when `α + β = P`, `αβ = Q`. -/
theorem lucasU_succ_of_roots (hs : α + β = P) (hp : α * β = Q) (n : ℕ) :
    lucasU P Q (n + 1) = α * lucasU P Q n + β ^ n := by
  subst hs hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, lucasU_add_two, ih]
    ring

/-- **`U_{n+1} = Σ_{j ≤ n} αʲ β^{n−j}`**, the complete homogeneous polynomial in the two roots: Hecke's `a_{pⁿ}` in its
Satake parameters. -/
theorem lucasU_eq_sum_of_roots (hs : α + β = P) (hp : α * β = Q) (n : ℕ) :
    lucasU P Q (n + 1) = ∑ j ∈ range (n + 1), α ^ j * β ^ (n - j) := by
  have hs' : β + α = P := by rw [add_comm]; exact hs
  have hp' : β * α = Q := by rw [mul_comm]; exact hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lucasU_succ_of_roots hs' hp' (n + 1), ih, sum_range_succ (fun j => α ^ j * β ^ (n + 1 - j)) (n + 1),
      mul_sum]
    rw [Nat.sub_self, pow_zero, mul_one, add_left_inj]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
    ring

/-- `(α − β) U_n = αⁿ − βⁿ`. -/
theorem lucasU_mul_sub_of_roots (hs : α + β = P) (hp : α * β = Q) (n : ℕ) :
    (α - β) * lucasU P Q n = α ^ n - β ^ n := by
  have h1 := lucasU_succ_of_roots hs hp n
  have h2 := lucasU_succ_of_roots (P := P) (Q := Q) (α := β) (β := α) (by rw [add_comm]; exact hs)
    (by rw [mul_comm]; exact hp) n
  linear_combination h2 - h1

/-- **The power sums of the two roots are `V`**: `V_n = αⁿ + βⁿ`. -/
theorem lucasV_eq_of_roots (hs : α + β = P) (hp : α * β = Q) (n : ℕ) : lucasV P Q n = α ^ n + β ^ n := by
  have h1 := lucasU_succ_of_roots hs hp n
  have h2 := lucasU_succ_of_roots (P := P) (Q := Q) (α := β) (β := α) (by rw [add_comm]; exact hs)
    (by rw [mul_comm]; exact hp) n
  rw [lucasV_eq]
  linear_combination h1 + h2 + lucasU P Q n * hs

/-- A root `α` of `X² − PX + Q` and `β = P − α` are the two roots: `α + β = P`, `αβ = Q`. -/
theorem roots_of_root (h : α ^ 2 - P * α + Q = 0) : α + (P - α) = P ∧ α * (P - α) = Q := by
  refine ⟨by ring, ?_⟩
  linear_combination -h

end Roots

/-! ### The vacuum, Mersenne, Fibonacci and Lucas -/

/-- **The vacuum `λ = q + 1`**: `U_m(q + 1, q) = 1 + q + ⋯ + q^{m−1}`. -/
theorem lucasU_vacuum (q : R) (m : ℕ) : lucasU (q + 1) q m = ∑ j ∈ range m, q ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [lucasU_succ_of_roots (α := 1) (β := q) (by ring) (by ring) m, ih, sum_range_succ]
    ring

/-- The vacuum's power sums: `V_k(q + 1, q) = q^k + 1`. -/
theorem lucasV_vacuum (q : R) (k : ℕ) : lucasV (q + 1) q k = q ^ k + 1 := by
  rw [lucasV_eq_of_roots (α := q) (β := 1) (by ring) (by ring), one_pow]

/-- The vacuum's boost invariant: `(q^k + 1)² − (q − 1)² U_k² = 4q^k`, with `(q − 1) U_k = q^k − 1`. -/
theorem vacuum_norm (q : R) (k : ℕ) :
    (q ^ k + 1) ^ 2 - (q - 1) ^ 2 * lucasU (q + 1) q k ^ 2 = 4 * q ^ k ∧
      (q - 1) * lucasU (q + 1) q k = q ^ k - 1 := by
  refine ⟨?_, ?_⟩
  · rw [← lucasV_vacuum]
    linear_combination lucas_norm (q + 1) q k
  · rw [lucasU_mul_sub_of_roots (α := q) (β := 1) (by ring) (by ring), one_pow]

/-- **At `q = 2` the vacuum is Mersenne's**: `U_m(3, 2) = 2^m − 1`. -/
theorem lucasU_mersenne (m : ℕ) : lucasU (3 : ℤ) 2 m = 2 ^ m - 1 := by
  rw [show (3 : ℤ) = 2 + 1 by norm_num, lucasU_vacuum]
  have h := geom_sum_mul (2 : ℤ) m
  norm_num at h
  exact h

theorem lucasU_eq_mersenne (m : ℕ) : lucasU (3 : ℤ) 2 m = (mersenne m : ℤ) := by
  rw [lucasU_mersenne, mersenne, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

/-- **Fibonacci is `U(1, −1)`.** -/
theorem lucasU_fib (n : ℕ) : lucasU (1 : ℤ) (-1) n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    rw [lucasU_add_two, h1, h2, Nat.fib_add_two]
    push_cast
    ring

/-- **The Lucas numbers** `L_n = V_n(1, −1)`: `2, 1, 3, 4, 7, 11, …`. -/
def lucas (n : ℕ) : ℤ := lucasV 1 (-1) n

theorem lucas_eq_fib (n : ℕ) : lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  rw [lucas, lucasV_eq, lucasU_fib, lucasU_fib, show n + 1 + 1 = n + 2 from rfl, Nat.fib_add_two]
  push_cast
  ring

theorem lucas_values :
    lucas 0 = 2 ∧ lucas 1 = 1 ∧ lucas 2 = 3 ∧ lucas 3 = 4 ∧ lucas 4 = 7 ∧ lucas 5 = 11 ∧ lucas 6 = 18 ∧
      lucas 7 = 29 ∧ lucas 8 = 47 ∧ lucas 9 = 76 ∧ lucas 10 = 123 := by
  decide +kernel

end Lucas

/-! ## 2. The harmonics of the shtuka are Lucas sequences -/

section Hecke

open Real

/-- **The Hecke harmonic at range `k` is `U_{k+1}(λ, q)`.** -/
theorem heckePow_eq_lucasU (q lam : ℝ) (k : ℕ) : RH.BoostRotation.heckePow q lam k = lucasU lam q (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [RH.BoostRotation.heckePow]
  | one => simp [RH.BoostRotation.heckePow]
  | more k h1 h2 =>
    simp only [RH.BoostRotation.heckePow]
    rw [h1, h2]
    exact (lucasU_add_two lam q (k + 1)).symm

/-- The harmonics over the Satake parameters: `a_k = Σ_j αʲ β^{k−j}` with `α + β = λ`, `αβ = q`. -/
theorem heckePow_eq_sum {q lam α β : ℝ} (hs : α + β = lam) (hp : α * β = q) (k : ℕ) :
    RH.BoostRotation.heckePow q lam k = ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j) := by
  rw [heckePow_eq_lucasU, lucasU_eq_sum_of_roots hs hp]

/-- The hyperbolic Weyl formula: `B_k(η) sinh η = sinh((k + 1)η)`. -/
theorem boostChar_mul_sinh (η : ℝ) (k : ℕ) :
    RH.BoostRotation.boostChar k η * sinh η = sinh (((k : ℝ) + 1) * η) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [RH.BoostRotation.boostChar_zero]
    | 1, _ =>
      rw [RH.BoostRotation.boostChar_one]
      push_cast
      rw [show ((1 : ℝ) + 1) * η = η + η by ring, sinh_add]
      ring
    | k + 2, ih =>
      rw [RH.BoostRotation.boostChar_succ_succ, sub_mul, mul_assoc, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      rw [show ((k : ℝ) + 2 + 1) * η = ((k : ℝ) + 1 + 1) * η + η by ring,
        show ((k : ℝ) + 1) * η = ((k : ℝ) + 1 + 1) * η - η by ring, sinh_add, sinh_sub]
      ring

/-- **Binet in boost form, `U`**: at `λ = 2√q cosh ξ`, `U_{k+1} sinh ξ = √q^k sinh((k + 1)ξ)`. -/
theorem lucasU_boost {q : ℝ} (hq : 0 ≤ q) (ξ : ℝ) (k : ℕ) :
    lucasU (2 * √q * cosh ξ) q (k + 1) * sinh ξ = √q ^ k * sinh (((k : ℝ) + 1) * ξ) := by
  rw [← heckePow_eq_lucasU, RH.BoostRotation.heckePow_boost hq, mul_assoc, boostChar_mul_sinh]

theorem lucasU_boost_div {q : ℝ} (hq : 0 ≤ q) {ξ : ℝ} (hξ : ξ ≠ 0) (k : ℕ) :
    lucasU (2 * √q * cosh ξ) q (k + 1) = √q ^ k * sinh (((k : ℝ) + 1) * ξ) / sinh ξ := by
  rw [eq_div_iff (sinh_ne_zero.2 hξ), lucasU_boost hq]

/-- The same harmonic is `√q^k B_k(ξ)`, the boost character of `RH.BoostRotation`. -/
theorem lucasU_boost_char {q : ℝ} (hq : 0 ≤ q) (ξ : ℝ) (k : ℕ) :
    lucasU (2 * √q * cosh ξ) q (k + 1) = √q ^ k * RH.BoostRotation.boostChar k ξ := by
  rw [← heckePow_eq_lucasU, RH.BoostRotation.heckePow_boost hq]

/-- **Binet in boost form, `V`**: at `λ = 2√q cosh ξ`, `V_k = 2√q^k cosh kξ`. -/
theorem lucasV_boost {q : ℝ} (hq : 0 ≤ q) (ξ : ℝ) (k : ℕ) :
    lucasV (2 * √q * cosh ξ) q k = 2 * √q ^ k * cosh ((k : ℝ) * ξ) := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h1 h2 =>
    rw [lucasV_add_two, h1, h2]
    have hc : cosh (((k + 2 : ℕ) : ℝ) * ξ) =
        2 * cosh ξ * cosh (((k + 1 : ℕ) : ℝ) * ξ) - cosh ((k : ℝ) * ξ) := by
      push_cast
      rw [show ((k : ℝ) + 2) * ξ = ((k : ℝ) + 1) * ξ + ξ by ring,
        show (k : ℝ) * ξ = ((k : ℝ) + 1) * ξ - ξ by ring, cosh_add, cosh_sub]
      ring
    rw [hc]
    linear_combination (2 * √q ^ k * cosh ((k : ℝ) * ξ)) * hss

/-- **Binet in rotation form, `U`**: at `λ = 2√q cos θ`, `U_{k+1} sin θ = √q^k sin((k + 1)θ)`. -/
theorem lucasU_rotation {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    lucasU (2 * √q * cos θ) q (k + 1) * sin θ = √q ^ k * sin (((k : ℝ) + 1) * θ) := by
  rw [← heckePow_eq_lucasU, RH.BoostRotation.heckePow_rotation hq, mul_assoc, RH.BoostRotation.su2Char_mul_sin]

/-- **Binet in rotation form, `V`**: at `λ = 2√q cos θ`, `V_k = 2√q^k cos kθ`. -/
theorem lucasV_rotation {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    lucasV (2 * √q * cos θ) q k = 2 * √q ^ k * cos ((k : ℝ) * θ) := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h1 h2 =>
    rw [lucasV_add_two, h1, h2]
    have hc : cos (((k + 2 : ℕ) : ℝ) * θ) =
        2 * cos θ * cos (((k + 1 : ℕ) : ℝ) * θ) - cos ((k : ℝ) * θ) := by
      push_cast
      rw [show ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ by ring,
        show (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ by ring, cos_add, cos_sub]
      ring
    rw [hc]
    linear_combination (2 * √q ^ k * cos ((k : ℝ) * θ)) * hss

/-- **The boost invariant is `cosh² − sinh² = 1`.** At `λ = 2√q cosh ξ` the discriminant is `D = (2√q sinh ξ)²`, and
`(V_k, √D U_k) = 2√q^k (cosh kξ, sinh kξ)`: the vacuum vector `2√q^k (1, 0)` boosted by the rapidity `kξ`. -/
theorem boost_pair {q : ℝ} (hq : 0 ≤ q) (ξ : ℝ) (k : ℕ) :
    (2 * √q * cosh ξ) ^ 2 - 4 * q = (2 * √q * sinh ξ) ^ 2 ∧
      lucasV (2 * √q * cosh ξ) q k = 2 * √q ^ k * cosh ((k : ℝ) * ξ) ∧
      2 * √q * sinh ξ * lucasU (2 * √q * cosh ξ) q k = 2 * √q ^ k * sinh ((k : ℝ) * ξ) := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  refine ⟨?_, lucasV_boost hq ξ k, ?_⟩
  · linear_combination 4 * √q ^ 2 * cosh_sq ξ + 4 * hss
  · rcases k with _ | k
    · simp
    · have := lucasU_boost hq ξ k
      push_cast
      linear_combination 2 * √q * this

/-- **Matter's invariant is `cos² + sin² = 1`.** At `λ = 2√q cos θ` the discriminant is `D = −(2√q sin θ)²`, and
`(V_k, √|D| U_k) = 2√q^k (cos kθ, sin kθ)`: the same vector rotated by `kθ`. -/
theorem rotation_pair {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    4 * q - (2 * √q * cos θ) ^ 2 = (2 * √q * sin θ) ^ 2 ∧
      lucasV (2 * √q * cos θ) q k = 2 * √q ^ k * cos ((k : ℝ) * θ) ∧
      2 * √q * sin θ * lucasU (2 * √q * cos θ) q k = 2 * √q ^ k * sin ((k : ℝ) * θ) := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  refine ⟨?_, lucasV_rotation hq θ k, ?_⟩
  · linear_combination -4 * hss - 4 * √q ^ 2 * sin_sq_add_cos_sq θ
  · rcases k with _ | k
    · simp
    · have := lucasU_rotation hq θ k
      push_cast
      linear_combination 2 * √q * this

end Hecke

/-! ## 3. The boost invariant is a norm equation -/

section Golden

open Real

/-- **The golden boost is Pell's equation**: `L_n² − 5F_n² = 4(−1)ⁿ`. -/
theorem lucas_sq_sub_five_fib_sq (n : ℕ) : lucas n ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1) ^ n := by
  rw [lucas, ← lucasU_fib]
  linear_combination lucas_norm (1 : ℤ) (-1) n

/-- Binet for the Lucas numbers: `L_n = φⁿ + ψⁿ`. -/
theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  have h := map_lucasV (1 : ℤ) (-1) (Int.castRingHom ℝ) n
  simp only [eq_intCast, Int.cast_one, Int.cast_neg] at h
  rw [lucas, h, lucasV_eq_of_roots goldenRatio_add_goldenConj goldenRatio_mul_goldenConj]

/-- Binet for Fibonacci: `√5 F_n = φⁿ − ψⁿ`. -/
theorem sqrt_five_mul_fib (n : ℕ) : √5 * (Nat.fib n : ℝ) = goldenRatio ^ n - goldenConj ^ n := by
  have h5 : √5 ≠ 0 := by positivity
  rw [coe_fib_eq]
  field_simp

theorem exp_mul_log_goldenRatio (n : ℕ) : exp (n * log goldenRatio) = goldenRatio ^ n := by
  rw [← log_pow, exp_log (pow_pos goldenRatio_pos n)]

theorem exp_neg_mul_log_goldenRatio (n : ℕ) :
    exp (-(n * log goldenRatio)) = (-1) ^ n * goldenConj ^ n := by
  rw [exp_neg, exp_mul_log_goldenRatio, ← inv_pow, inv_goldenRatio, neg_pow]

theorem two_cosh_golden (n : ℕ) :
    2 * cosh (n * log goldenRatio) = goldenRatio ^ n + (-1) ^ n * goldenConj ^ n := by
  rw [cosh_eq, exp_mul_log_goldenRatio, exp_neg_mul_log_goldenRatio]
  ring

theorem two_sinh_golden (n : ℕ) :
    2 * sinh (n * log goldenRatio) = goldenRatio ^ n - (-1) ^ n * goldenConj ^ n := by
  rw [sinh_eq, exp_mul_log_goldenRatio, exp_neg_mul_log_goldenRatio]
  ring

/-- **At even steps of the golden rapidity** `log φ`: `2 cosh = L_n`, `2 sinh = √5 F_n`. -/
theorem golden_boost_even {n : ℕ} (hn : Even n) :
    2 * cosh (n * log goldenRatio) = lucas n ∧ 2 * sinh (n * log goldenRatio) = √5 * Nat.fib n := by
  rw [two_cosh_golden, two_sinh_golden, lucas_binet, sqrt_five_mul_fib, hn.neg_one_pow]
  constructor <;> ring

/-- **At odd steps** the two swap: `2 cosh = √5 F_n`, `2 sinh = L_n`. -/
theorem golden_boost_odd {n : ℕ} (hn : Odd n) :
    2 * cosh (n * log goldenRatio) = √5 * Nat.fib n ∧ 2 * sinh (n * log goldenRatio) = lucas n := by
  rw [two_cosh_golden, two_sinh_golden, lucas_binet, sqrt_five_mul_fib, hn.neg_one_pow]
  constructor <;> ring

/-- Check (thesis Ch 7 l. 104, Ch 13 §13.1.30, "orbit-a"): the roots `1/φ, −φ` of `T² + T − 1` have power sums
`V_k(−1, −1) = (−1)^k L_k`. This is the Lucas sequence of a Galois orbit of eigenvalues (`P = −1`, `Q = −1`), not the
Satake sequence `U(λ, q)` of one eigenvalue. -/
theorem golden_orbit_power_sums (k : ℕ) :
    goldenRatio⁻¹ ^ k + (-goldenRatio) ^ k = lucasV (-1 : ℝ) (-1) k ∧
      lucasV (-1 : ℝ) (-1) k = (-1) ^ k * lucas k := by
  have h1 : goldenRatio⁻¹ + -goldenRatio = -1 := by
    rw [inv_goldenRatio]
    linear_combination -goldenRatio_add_goldenConj
  have h2 : goldenRatio⁻¹ * -goldenRatio = -1 := by
    rw [inv_goldenRatio]
    linear_combination goldenConj_mul_goldenRatio
  refine ⟨(lucasV_eq_of_roots h1 h2 k).symm, ?_⟩
  rw [lucasV_eq_of_roots h1 h2 k, lucas_binet, inv_goldenRatio, neg_pow, neg_pow (goldenRatio)]
  ring

end Golden

section Frobenius

open QuadraticAlgebra

variable {R : Type*} [CommRing R] (P Q : R)

/-- **The Frobenius root** `ω` of `X² − PX + Q`, in `R[ω] = QuadraticAlgebra R (−Q) P`: `ω² − Pω + Q = 0`. -/
theorem omega_root : (ω : QuadraticAlgebra R (-Q) P) ^ 2 - P • ω + Q • 1 = 0 := by
  ext <;> simp [pow_two]

/-- `ω^{n+1} = −Q U_n + U_{n+1} ω`. -/
theorem omega_pow_succ (n : ℕ) :
    (ω : QuadraticAlgebra R (-Q) P) ^ (n + 1) = ⟨-Q * lucasU P Q n, lucasU P Q (n + 1)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ', ih, omega_mul_mk, show n + 1 + 1 = n + 2 from rfl, lucasU_add_two P Q n]
    congr 1
    ring

/-- `N(ω) = Q`. -/
theorem norm_omega : QuadraticAlgebra.norm (ω : QuadraticAlgebra R (-Q) P) = Q := by
  simp [QuadraticAlgebra.norm_def]

/-- **`N(ωᵏ) = Qᵏ`.** -/
theorem norm_omega_pow (k : ℕ) : QuadraticAlgebra.norm ((ω : QuadraticAlgebra R (-Q) P) ^ k) = Q ^ k := by
  rw [map_pow, norm_omega]

/-- **`Tr(ωᵏ) = V_k`**: the power sums of the two roots. -/
theorem trace_omega_pow (k : ℕ) :
    QuadraticAlgebra.trace ((ω : QuadraticAlgebra R (-Q) P) ^ k) = lucasV P Q k := by
  rcases k with _ | k
  · simp
  · rw [omega_pow_succ, QuadraticAlgebra.trace_def, lucasV_eq P Q (k + 1), show k + 1 + 1 = k + 2 from rfl,
      lucasU_add_two P Q k]
    dsimp only
    ring

/-- The norm form: `4N(x + yω) = (2x + Py)² − (P² − 4Q) y²`. -/
theorem four_norm (x y : R) :
    4 * QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra R (-Q) P) = (2 * x + P * y) ^ 2 - (P ^ 2 - 4 * Q) * y ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  dsimp only
  ring

/-- **The boost invariant is the norm of the Frobenius power**:
`V_k² − (P² − 4Q) U_k² = 4N(ωᵏ)`, and `N(ωᵏ) = Qᵏ`. -/
theorem norm_equation (k : ℕ) :
    lucasV P Q k ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 =
      4 * QuadraticAlgebra.norm ((ω : QuadraticAlgebra R (-Q) P) ^ k) := by
  rcases k with _ | k
  · simp
    norm_num
  · rw [omega_pow_succ, four_norm, ← trace_omega_pow P Q (k + 1), omega_pow_succ, QuadraticAlgebra.trace_def]

/-- **Matter is a representation by a positive definite form.** Under Ramanujan's bound `λ² < 4q` the discriminant
`D = λ² − 4q` is negative and `V_k² + |D| U_k² = 4qᵏ`. -/
theorem matter_norm {lam q : ℤ} (h : lam ^ 2 < 4 * q) (k : ℕ) :
    0 < 4 * q - lam ^ 2 ∧ lucasV lam q k ^ 2 + (4 * q - lam ^ 2) * lucasU lam q k ^ 2 = 4 * q ^ k :=
  ⟨by linarith, by linear_combination lucas_norm lam q k⟩

/-- Under Ramanujan the norm form `x² + λxy + qy²` of `ℤ[ω]` is positive definite. -/
theorem matter_norm_pos {lam q : ℤ} (h : lam ^ 2 < 4 * q) {x y : ℤ} (hxy : (x, y) ≠ (0, 0)) :
    0 < QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-q) lam) := by
  have h4 := four_norm lam q x y
  have hD : 0 < 4 * q - lam ^ 2 := by linarith
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hxy rfl
    have : 0 < x ^ 2 := by positivity
    nlinarith
  · have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * x + lam * y), mul_pos hD this]

end Frobenius

/-! ## 4. The trace formula counts solutions of the norm equation -/

section Eichler

/-- **The integer solutions `(s, D)` of `s² + D = 4n`, `D ≥ 0`**: the trace `s` and the absolute discriminant
`D = 4n − s²` of an element of norm `n` (`ω` in `QuadraticAlgebra ℤ (−n) s`). -/
noncomputable def normSolutions (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * n) ×ˢ Finset.Icc 0 (4 * (n : ℤ))).filter fun x => x.1 ^ 2 + x.2 = 4 * n

theorem mem_normSolutions {n : ℕ} {x : ℤ × ℤ} : x ∈ normSolutions n ↔ x.1 ^ 2 + x.2 = 4 * n ∧ 0 ≤ x.2 := by
  unfold normSolutions
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h0, -⟩, h⟩
    exact ⟨h, h0⟩
  · rintro ⟨h, h0⟩
    have hs : x.1 ^ 2 ≤ 4 * (n : ℤ) := by linarith
    have h1 : x.1 ≤ 2 * n := by nlinarith
    have h2 : -(2 * (n : ℤ)) ≤ x.1 := by nlinarith
    exact ⟨⟨⟨h2, h1⟩, h0, by nlinarith [sq_nonneg x.1]⟩, h⟩

/-- **The bijection**: the solutions are the image of Eichler's index `s² ≤ 4n` (`RH.CMCorners.traceRange`) under
`s ↦ (s, 4n − s²)`. -/
theorem normSolutions_eq_image (n : ℕ) :
    normSolutions n = (RH.CMCorners.traceRange n).toFinset.image fun s => (s, 4 * (n : ℤ) - s ^ 2) := by
  ext ⟨s, D⟩
  simp only [mem_normSolutions, Finset.mem_image, List.mem_toFinset, RH.CMCorners.mem_traceRange, Prod.mk.injEq]
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨s, by linarith, rfl, by linarith⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨by ring, by linarith⟩

theorem card_normSolutions (n : ℕ) : (normSolutions n).card = (RH.CMCorners.traceRange n).length := by
  rw [normSolutions_eq_image, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    List.toFinset_card_of_nodup (RH.CMCorners.nodup_traceRange n)]

/-- **Eichler's sum runs over the solutions of the norm equation**: for any weight `H`,
`Σ_{s² ≤ 4n} H(4n − s²) = Σ_{s² + D = 4n, D ≥ 0} H(D)`. -/
theorem eichler_index_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (H : ℕ → M) :
    ((RH.CMCorners.traceRange n).map fun s => H (4 * (n : ℤ) - s ^ 2).toNat).sum =
      ∑ x ∈ normSolutions n, H x.2.toNat := by
  rw [normSolutions_eq_image, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1),
    List.sum_toFinset _ (RH.CMCorners.nodup_traceRange n)]

/-- The tree's instance (`RH.CMCorners.eichlerSum`, Gross's `H` at 167), at every `n`. -/
theorem eichlerSum_eq_normSolutions (n : ℕ) :
    RH.CMCorners.eichlerSum n = ∑ x ∈ normSolutions n, RH.CMCorners.hurwitz167 x.2.toNat :=
  eichler_index_sum n RH.CMCorners.hurwitz167

theorem zero_mem_normSolutions {n : ℕ} {s : ℤ} : (s, 0) ∈ normSolutions n ↔ s ^ 2 = 4 * n := by
  rw [mem_normSolutions]
  simp

/-- **The `D = 0` term occurs exactly when `n` is a square.** -/
theorem exists_zero_disc_iff (n : ℕ) : (∃ s : ℤ, (s, 0) ∈ normSolutions n) ↔ IsSquare n := by
  simp only [zero_mem_normSolutions]
  constructor
  · rintro ⟨s, hs⟩
    rcases Int.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h4 : 4 * ((n : ℤ) - t * t) = 0 := by linear_combination -hs
      have h0 : (n : ℤ) = t * t := by omega
      refine ⟨t.natAbs, ?_⟩
      have : ((t.natAbs * t.natAbs : ℕ) : ℤ) = t * t := by
        rw [Nat.cast_mul]
        exact Int.natAbs_mul_self' t
      exact_mod_cast h0.trans this.symm
    · exfalso
      have h' : 2 * (2 * t ^ 2 + 2 * t - 2 * (n : ℤ)) = -1 := by linear_combination hs
      generalize 2 * t ^ 2 + 2 * t - 2 * (n : ℤ) = A at h'
      omega
  · rintro ⟨r, hr⟩
    exact ⟨2 * r, by rw [hr]; push_cast; ring⟩

/-- **The `k`-th power of a Frobenius is a solution**: for an integer trace `λ` at `q` with `λ² ≤ 4q`, the pair
`(V_k, (4q − λ²) U_k²)` solves the norm equation at `n = qᵏ`: the trace of `ωᵏ` and the discriminant of the order of
conductor `|U_k|` in `ℤ[ω]`. -/
theorem frobenius_mem_normSolutions {lam : ℤ} {q : ℕ} (h : lam ^ 2 ≤ 4 * q) (k : ℕ) :
    (lucasV lam (q : ℤ) k, (4 * q - lam ^ 2) * lucasU lam (q : ℤ) k ^ 2) ∈ normSolutions (q ^ k) := by
  rw [mem_normSolutions]
  refine ⟨?_, mul_nonneg (by linarith) (sq_nonneg _)⟩
  push_cast
  linear_combination lucas_norm lam (q : ℤ) k

end Eichler

/-! ## 5. Strong divisibility and the photon ladder -/

section Gcd

/-- `U_{n+1}` is prime to `Q` when `P` is (`U_{n+1} ≡ Pⁿ mod Q`). -/
theorem isCoprime_lucasU_Q {P Q : ℤ} (h : IsCoprime P Q) (n : ℕ) : IsCoprime (lucasU P Q (n + 1)) Q := by
  induction n with
  | zero => simpa using isCoprime_one_left
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, lucasU_add_two, IsCoprime.sub_mul_left_left_iff]
    exact h.mul_left ih

/-- Consecutive terms are coprime. -/
theorem isCoprime_lucasU_succ {P Q : ℤ} (h : IsCoprime P Q) (n : ℕ) :
    IsCoprime (lucasU P Q n) (lucasU P Q (n + 1)) := by
  induction n with
  | zero => simpa using isCoprime_zero_left.2 isUnit_one
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, lucasU_add_two, IsCoprime.mul_sub_right_right_iff]
    exact (isCoprime_lucasU_Q h n).mul_right ih.symm

theorem int_gcd_mul_of_isCoprime {a c b : ℤ} (h : IsCoprime a c) : Int.gcd a (c * b) = Int.gcd a b := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul]
  have hc : Nat.Coprime c.natAbs a.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs] at h
    exact Nat.Coprime.symm h
  exact Nat.Coprime.gcd_mul_left_cancel_right _ hc

theorem gcd_lucasU_add_self {P Q : ℤ} (h : IsCoprime P Q) (m n : ℕ) :
    Int.gcd (lucasU P Q m) (lucasU P Q (n + m)) = Int.gcd (lucasU P Q m) (lucasU P Q n) := by
  rcases m with _ | m
  · simp
  · rw [show n + (m + 1) = n + m + 1 by ring, lucasU_add P Q n m,
      show lucasU P Q (n + 1) * lucasU P Q (m + 1) - Q * lucasU P Q n * lucasU P Q m
        = -((Q * lucasU P Q m) * lucasU P Q n) + lucasU P Q (n + 1) * lucasU P Q (m + 1) by ring,
      Int.gcd_add_mul_right_right, Int.gcd_neg]
    exact int_gcd_mul_of_isCoprime ((isCoprime_lucasU_Q h m).mul_right (isCoprime_lucasU_succ h m).symm)

theorem gcd_lucasU_add_mul_self {P Q : ℤ} (h : IsCoprime P Q) (m n : ℕ) :
    ∀ k, Int.gcd (lucasU P Q m) (lucasU P Q (n + k * m)) = Int.gcd (lucasU P Q m) (lucasU P Q n)
  | 0 => by simp
  | k + 1 => by
    rw [← gcd_lucasU_add_mul_self h m n k, add_mul, ← add_assoc, one_mul, gcd_lucasU_add_self h]

/-- **Lucas sequences are strong divisibility sequences** (Lucas 1878): `gcd(U_m, U_n) = |U_{gcd(m, n)}|` when `P` and
`Q` are coprime. -/
theorem lucasU_gcd {P Q : ℤ} (h : IsCoprime P Q) (m n : ℕ) :
    Int.gcd (lucasU P Q m) (lucasU P Q n) = (lucasU P Q (Nat.gcd m n)).natAbs := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp
  | H1 m n _ h' =>
    rw [← Nat.gcd_rec m n] at h'
    conv_lhs => rw [← Nat.mod_add_div' n m]
    rwa [gcd_lucasU_add_mul_self h m (n % m) (n / m), Int.gcd_comm]

theorem isStrongDvdSequence_lucasU {P Q : ℤ} (h : IsCoprime P Q) :
    Nat.IsStrongDvdSequence fun n => (lucasU P Q n).natAbs :=
  fun a b => lucasU_gcd h a b

/-- Check: at `P = 1`, `Q = −1` this is Mathlib's `Nat.fib_gcd`. -/
theorem fib_gcd_of_lucas (m n : ℕ) : Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n) := by
  have h := lucasU_gcd (P := (1 : ℤ)) (Q := -1) isCoprime_one_left m n
  rw [lucasU_fib, lucasU_fib, lucasU_fib, Int.gcd_natCast_natCast, Int.natAbs_natCast] at h
  exact h.symm

/-- The vacuum's `P = q + 1` and `Q = q` are always coprime. -/
theorem isCoprime_vacuum (q : ℤ) : IsCoprime (q + 1) q := ⟨1, -1, by ring⟩

/-- **The photon ladder divides**: `1 + q + ⋯ + q^{m−1}` divides `1 + q + ⋯ + q^{mk−1}`, at every `q`. -/
theorem ladder_dvd (q m k : ℕ) : (∑ j ∈ range m, q ^ j) ∣ ∑ j ∈ range (m * k), q ^ j := by
  have h := lucasU_dvd_mul ((q : ℤ) + 1) (q : ℤ) m k
  rw [lucasU_vacuum, lucasU_vacuum] at h
  exact_mod_cast h

/-- The same as `(q^m − 1)/(q − 1) ∣ (q^{mk} − 1)/(q − 1)`. -/
theorem ladder_dvd_div {q : ℕ} (hq : 2 ≤ q) (m k : ℕ) : (q ^ m - 1) / (q - 1) ∣ (q ^ (m * k) - 1) / (q - 1) := by
  rw [← Nat.geomSum_eq hq, ← Nat.geomSum_eq hq]
  exact ladder_dvd q m k

/-- **The photon ladder is a strong divisibility sequence at every `q`**. -/
theorem ladder_gcd (q m n : ℕ) :
    Nat.gcd (∑ j ∈ range m, q ^ j) (∑ j ∈ range n, q ^ j) = ∑ j ∈ range (Nat.gcd m n), q ^ j := by
  have h := lucasU_gcd (isCoprime_vacuum (q : ℤ)) m n
  rw [lucasU_vacuum, lucasU_vacuum, lucasU_vacuum] at h
  have e : ∀ t, (∑ j ∈ range t, (q : ℤ) ^ j) = ((∑ j ∈ range t, q ^ j : ℕ) : ℤ) := fun t => by push_cast; rfl
  rw [e, e, e, Int.gcd_natCast_natCast, Int.natAbs_natCast] at h
  exact h

theorem isStrongDvdSequence_ladder (q : ℕ) : Nat.IsStrongDvdSequence fun m => ∑ j ∈ range m, q ^ j :=
  fun a b => ladder_gcd q a b

end Gcd

section Photon

/-- **The shtuka's photon count is the vacuum's ladder plus the middle rung**:
`photonCount n p = U_{n−1}(p + 1, p) + p^{n/2−1}`. -/
theorem photonCount_eq (n p : ℕ) :
    (RH.ShtukaFamily.photonCount n p : ℤ) = lucasU ((p : ℤ) + 1) p (n - 1) + (p : ℤ) ^ (n / 2 - 1) := by
  rw [lucasU_vacuum]
  unfold RH.ShtukaFamily.photonCount
  push_cast
  rfl

/-- **The photon count is `U_{m+1} V_m` of the vacuum**: `photonCount (2m + 2) p = (1 + p + ⋯ + p^m)(p^m + 1)`. -/
theorem photonCount_factor (m p : ℕ) :
    RH.ShtukaFamily.photonCount (2 * m + 2) p = (∑ j ∈ range (m + 1), p ^ j) * (p ^ m + 1) := by
  have h := lucasU_mul_lucasV ((p : ℤ) + 1) (p : ℤ) m
  rw [lucasU_vacuum, lucasU_vacuum, lucasV_vacuum] at h
  have e : ((RH.ShtukaFamily.photonCount (2 * m + 2) p : ℕ) : ℤ) =
      ∑ j ∈ range (2 * m + 1), (p : ℤ) ^ j + (p : ℤ) ^ m := by
    rw [photonCount_eq, lucasU_vacuum, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
      show (2 * m + 2) / 2 - 1 = m by omega]
  have : ((RH.ShtukaFamily.photonCount (2 * m + 2) p : ℕ) : ℤ) =
      ((((∑ j ∈ range (m + 1), p ^ j) * (p ^ m + 1) : ℕ)) : ℤ) := by
    rw [e, ← h]
    push_cast
    ring
  exact_mod_cast this

/-- At rank `8k` (`k ≥ 1`): `photonCount (8k) p = (1 + p + ⋯ + p^{4k−1})(p^{4k−1} + 1)`. -/
theorem photonCount_shtuka (k p : ℕ) :
    RH.ShtukaFamily.photonCount (8 * (k + 1)) p =
      (∑ j ∈ range (4 * (k + 1)), p ^ j) * (p ^ (4 * k + 3) + 1) := by
  rw [show 8 * (k + 1) = 2 * (4 * k + 3) + 2 by ring, photonCount_factor, show 4 * k + 3 + 1 = 4 * (k + 1) by ring]

/-- `(1 + p)(1 + p²) = 1 + p + p² + p³` divides every photon count of the shtuka. -/
theorem ladder_four_dvd_photonCount (k p : ℕ) :
    (∑ j ∈ range 4, p ^ j) ∣ RH.ShtukaFamily.photonCount (8 * (k + 1)) p := by
  rw [photonCount_shtuka]
  exact Dvd.dvd.mul_right (ladder_dvd p 4 (k + 1)) _

/-- Check: at `p = 2`, rank 8, the photon count is `15 · 9 = 135`, `E₈`'s neighbour count. -/
theorem photonCount_eight_two : RH.ShtukaFamily.photonCount 8 2 = 135 ∧ (∑ j ∈ range 4, 2 ^ j) * (2 ^ 3 + 1) = 135 := by
  refine ⟨by decide, by decide⟩

end Photon

/-! ## 6. Ramanujan–Nagell -/

section Nagell

/-- **Nagell type**: whenever `U_n(P, Q) = ±1`, `V_n² + (4Q − P²) = 4Qⁿ`. -/
theorem nagell_type {P Q : ℤ} {n : ℕ} (h : lucasU P Q n = 1 ∨ lucasU P Q n = -1) :
    lucasV P Q n ^ 2 + (4 * Q - P ^ 2) = 4 * Q ^ n := by
  have := lucas_norm P Q n
  rcases h with h | h <;> rw [h] at this <;> linear_combination this

/-- At `q = 2`, `λ = 1` (`D = −7`): `U_n = ±1` gives `V_n² + 7 = 2^{n+2}`. -/
theorem ramanujan_nagell_of_unit {n : ℕ} (h : lucasU (1 : ℤ) 2 n = 1 ∨ lucasU (1 : ℤ) 2 n = -1) :
    lucasV (1 : ℤ) 2 n ^ 2 + 7 = 2 ^ (n + 2) := by
  have := nagell_type h
  rw [pow_add]
  linear_combination this

/-- **`|U_n(1, 2)| = 1` at `n = 1, 2, 3, 5, 13`.** -/
theorem nagell_units :
    lucasU (1 : ℤ) 2 1 = 1 ∧ lucasU (1 : ℤ) 2 2 = 1 ∧ lucasU (1 : ℤ) 2 3 = -1 ∧ lucasU (1 : ℤ) 2 5 = -1 ∧
      lucasU (1 : ℤ) 2 13 = -1 := by
  decide +kernel

theorem nagell_traces :
    lucasV (1 : ℤ) 2 1 = 1 ∧ lucasV (1 : ℤ) 2 2 = -3 ∧ lucasV (1 : ℤ) 2 3 = -5 ∧ lucasV (1 : ℤ) 2 5 = 11 ∧
      lucasV (1 : ℤ) 2 13 = -181 := by
  decide +kernel

/-- **The five Ramanujan–Nagell solutions from the Lucas sequence**: `x² + 7 = 2^m` at
`(x, m) = (1, 3), (3, 4), (5, 5), (11, 7), (181, 15)`, each with `x = |V_n(1, 2)|`, `m = n + 2`, `U_n(1, 2) = ±1`. -/
theorem ramanujan_nagell_five :
    (1 : ℤ) ^ 2 + 7 = 2 ^ 3 ∧ (3 : ℤ) ^ 2 + 7 = 2 ^ 4 ∧ (5 : ℤ) ^ 2 + 7 = 2 ^ 5 ∧ (11 : ℤ) ^ 2 + 7 = 2 ^ 7 ∧
      (181 : ℤ) ^ 2 + 7 = 2 ^ 15 := by
  obtain ⟨u1, u2, u3, u5, u13⟩ := nagell_units
  obtain ⟨v1, v2, v3, v5, v13⟩ := nagell_traces
  have e1 := ramanujan_nagell_of_unit (Or.inl u1)
  have e2 := ramanujan_nagell_of_unit (Or.inl u2)
  have e3 := ramanujan_nagell_of_unit (Or.inr u3)
  have e5 := ramanujan_nagell_of_unit (Or.inr u5)
  have e13 := ramanujan_nagell_of_unit (Or.inr u13)
  rw [v1] at e1
  rw [v2] at e2
  rw [v3] at e3
  rw [v5] at e5
  rw [v13] at e13
  refine ⟨e1, ?_, ?_, e5, ?_⟩
  · linear_combination e2
  · linear_combination e3
  · linear_combination e13

end Nagell

end RH.LucasDiophantine
