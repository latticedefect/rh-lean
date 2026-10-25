import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Prime.Basic
import Framework.Substrate.LucasFibonacciFramework

/-!
# `ArithmeticSkeleton` — the ℚ(√5) number-theoretic skeleton of the framework

## What this file certifies

The framework lives over the real quadratic field `ℚ(√5) = ℚ(φ)` — the splitting
field of the orbit-a polynomial `T² + T − 1` (see
`Framework/OrbitPolynomials/OrbitAPolynomial.lean`), with discriminant `5 = S`
(the ramified dimensional prime). Old-thesis Chapter 5 §5.4 ("Advanced Number
Theory") collected four arithmetic structures that all descend from this one field.
This file ports their integer content to Lean (the irrational `φ`-level statements
stay in the prose; here we certify the integer shadows that survive `decide`).

The four structures:

1. **Matter/force splitting.** Every prime is inert, split, or ramified in `ℚ(√5)`
   (quadratic reciprocity: `p` inert ⟺ `p ≡ ±2 (mod 5)`). The seven nontrivial E₈
   Coxeter exponents `{7, 11, 13, 17, 19, 23, 29}` split cleanly into a **matter**
   sector (inert, opaque to the golden vacuum) and a **force** sector (split, "sees"
   the golden ratio):
   - inert `{7, 13, 17, 23}`, sum `60 = S · Z_A = |A₅|` (icosahedral rotation group)
     = `{b, N₊, H(197), H(263)}` — frustration + Atkin-Lehner + two lepton class numbers;
   - split `{11, 19, 29}`, sum `59` (a supersingular prime of E₁₉₇, and a Monster
     prime factor of `196883 = 47·59·71`) = `{β₀, m₆, H(349)}` — QCD + Frobenius +
     tau class number.
   Their total is `119 = b · m₅ = 7 · 17`. The Sym² values `a_p² − p` at the split
   primes are `{5, −10, 20} = S · {1, −σ₁^(b), σ₁}`, product `−1000 = −(mod-deg)³`.

2. **Orbit-a power sums = signed Lucas numbers.** The power sums `p_k = r₁ᵏ + r₂ᵏ`
   of the roots of `T² + T − 1` satisfy `p_k = −p_{k−1} + p_{k−2}` and equal
   `(−1)ᵏ L_k`. Their magnitudes recover the framework constants in order:
   `|p_2..p_7| = {3, 4, 7, 11, 18, 29} = {n_c, σ₁, b, β₀, 18, m₈} = L_2..L_7`.

3. **The Chebyshev doubling tower.** The Hecke relation `T₄ = T₂² − 2I` doubles
   eigenvalues by `λ ↦ λ² − 2`. The Eisenstein eigenvalue `λ = 3` orbits as
   `3 → 7 → 47 → 2207`, which is **Lucas at powers of two** `L₂, L₄, L₈, L₁₆`
   (the doubling identity `L_{2n} = L_n² − 2` for even `n`). A *separate* reading
   notes `n_c, b, H = 2²−1, 2³−1, 2⁴−1 = 3, 7, 15` are the Mersenne numbers
   `M₂, M₃, M₄`. (Old §5.4 conflated these two sequences — writing "3→7→47 =
   2^{k+1}−1"; that is FALSE at the third term, `47 ≠ 15`. Both readings are real
   but distinct; this file keeps them separate.) Three doublings of the orbit-b
   ground produce the pion: `Q_b^{(T₈)}(0) = 74529 = 273²` with `273 = σ₄ − S` the
   pion backbone.

4. **Twin primes bracket FCC coordination.** `K₂ = 6` sits between the twin pair
   `(5, 7)` with product `35 = S · b`; `K₃ = 12` (the kissing number) between
   `(11, 13)` with product `143 = β₀ · N₊`; `α⁻¹ = 137` is itself a twin
   `(137, 139)`; and `L₁₁ = 199` is the twin of the electron conductor `p_e = 197`.
   Of the seven nontrivial E₈ Coxeter exponents, **six are Fibonacci-prime indices**
   (`F_n` prime for `n ∈ {7, 11, 13, 17, 23, 29}`); only `m₆ = 19` fails, and the
   failure factors as `F₁₉ = 4181 = 37 · 113`.

## Tier discipline

- The integer identities below: **theorem-grade** (`decide` / `native_decide`).
- The splitting behaviour (inert/split via `p ≡ ±2 (mod 5)`): theorem-grade
  (quadratic reciprocity); here we certify the *sums* and *products*, the prose
  carries the reciprocity statement.
- The matter/force *reading* (inert = matter, split = forces) and the three-zetas
  triangle: **identification-grade** (prose, Chapter 13 §13.1.5–§13.1.7).

## Source pointers

- `thesis/chapters/ch5_predictions.md` §5.4 (Advanced Number Theory): the
  Fibonacci-Lucas closure, twin-prime structure, Chebyshev doubling tower,
  Pell-Chebyshev correspondence, prime-splitting matter/force classification,
  and the three zetas.
- Destinations: thesis_final Chapter 13 §13.1.5 (matter/force), §13.1.6 (Chebyshev
  tower), §13.1.7 (twin primes + three zetas).

## Cross-references

- `Framework/Substrate/LucasFibonacciFramework.lean` — `lucas`, `fib`, and the
  base values (`L_5 = 11`, `L_8 = 47`, `F_4 = 3`, …) reused here.
- `Framework/OrbitPolynomials/OrbitAPolynomial.lean` — `T² + T − 1`, roots `1/φ, −φ`.
- `Framework/Substrate/CrystallizationPrimes.lean` — `{2,3,5}` = inert/inert/ramified.
- `Framework/Brandt/MonsterFirstIrrep.lean` — `59` as a Monster prime factor.
-/

namespace Framework.Brandt

open Framework.Substrate (lucas fib)

/-! ## 1. Matter/force splitting of the E₈ Coxeter exponents in ℚ(√5) -/

/-- Inert (matter) Coxeter exponents `{7, 13, 17, 23}` sum to `60 = S · Z_A = |A₅|`. -/
theorem inert_coxeter_sum : 7 + 13 + 17 + 23 = 60 := by decide

/-- `60 = S · Z_A` (and `= |A₅|`, the icosahedral rotation group order). -/
theorem inert_sum_is_icosahedral : (60 : Nat) = 5 * 12 := by sage

/-- Split (force) Coxeter exponents `{11, 19, 29}` sum to `59`. -/
theorem split_coxeter_sum : 11 + 19 + 29 = 59 := by sage

/-- `59` is prime — a supersingular prime of E₁₉₇ and a Monster prime factor. -/
theorem split_sum_is_prime : Nat.Prime 59 := by native_decide

/-- Total of inert + split sectors: `60 + 59 = 119 = b · m₅ = 7 · 17`. -/
theorem coxeter_total_factors : 60 + 59 = 7 * 17 := by sage

/-- Sym² `= a_p² − p` at the three split Coxeter primes equals `S · {1, −σ₁^(b), σ₁}`. -/
theorem sym2_split_scaling : ([5, -10, 20] : List Int) = [1, -2, 4].map (fun x => 5 * x) := by
  decide

/-- The split-sector Sym² product `5 · (−10) · 20 = −1000 = −(mod-deg E₁₉₇)³`. -/
theorem sym2_split_product : (5 : Int) * (-10) * 20 = -1000 := by sage

/-! ## 2. Orbit-a power sums = signed Lucas numbers

`p_k = r₁ᵏ + r₂ᵏ` for the roots of `T² + T − 1` (so `r₁+r₂ = −1`, `r₁r₂ = −1`).
Newton's identity gives the recurrence `p_k = −p_{k−1} + p_{k−2}`, with `p_0 = 2`,
`p_1 = −1`. -/
def orbitAPowerSum : Nat → Int
  | 0 => 2
  | 1 => -1
  | n + 2 => - orbitAPowerSum (n + 1) + orbitAPowerSum n

/-- `p_k = (−1)ᵏ L_k`: the orbit-a power sums are the signed Lucas numbers. -/
theorem orbitA_powersum_is_signed_lucas :
    (List.range 8).map orbitAPowerSum
      = (List.range 8).map (fun k => (-1 : Int) ^ k * (lucas k : Int)) := by native_decide

/-- `|p_2..p_7| = {3, 4, 7, 11, 18, 29} = {n_c, σ₁, b, β₀, 18, m₈}` — the framework
    constants recovered in order by orbit-a walk depth. -/
theorem orbitA_powersums_are_framework_constants :
    [orbitAPowerSum 2, orbitAPowerSum 3, orbitAPowerSum 4,
     orbitAPowerSum 5, orbitAPowerSum 6, orbitAPowerSum 7]
      = [3, -4, 7, -11, 18, -29] := by decide

/-! ## 3. The Chebyshev doubling tower (`T₄ = T₂² − 2I`) -/

/-- The eigenvalue-doubling map `λ ↦ λ² − 2`. -/
def cheb (x : Int) : Int := x * x - 2

/-- The Eisenstein eigenvalue `λ = 3` orbits as `3 → 7 → 47 → 2207`. -/
theorem eisenstein_orbit_3_7_47 :
    cheb 3 = 7 ∧ cheb 7 = 47 ∧ cheb 47 = 2207 := by decide

/-- That orbit IS Lucas at powers of two: `L₂, L₄, L₈, L₁₆ = 3, 7, 47, 2207`
    (the doubling identity `L_{2n} = L_n² − 2` at even `n`). -/
theorem eisenstein_orbit_is_lucas_pow2 :
    lucas 2 = 3 ∧ lucas 4 = 7 ∧ lucas 8 = 47 ∧ lucas 16 = 2207 := by native_decide

/-- The Lucas doubling steps realize `cheb`: `L₄ = cheb L₂`, `L₈ = cheb L₄`. -/
theorem lucas_doubling_steps :
    (lucas 4 : Int) = cheb (lucas 2) ∧ (lucas 8 : Int) = cheb (lucas 4) := by native_decide

/-- The *separate* Mersenne reading: `n_c, b, H = 2²−1, 2³−1, 2⁴−1 = 3, 7, 15`
    (`M₂, M₃, M₄`). Note `15 ≠ 47`: the Mersenne sequence and the Chebyshev/Lucas
    orbit agree only at the first two terms — old §5.4's "`3→7→47 = 2^{k+1}−1`"
    conflated them. -/
theorem mersenne_color_frustration_classnumber :
    ((2 ^ 2 - 1 : Nat), (2 ^ 3 - 1 : Nat), (2 ^ 4 - 1 : Nat)) = (3, 7, 15) := by decide

/-- Mersenne `M₄ = 15 ≠ 47 = L₈`: the two towers diverge at the third term. -/
theorem mersenne_differs_from_lucas_at_third : (2 ^ 4 - 1 : Nat) ≠ lucas 8 := by native_decide

/-- Three doublings of the orbit-b ground give the pion:
    `Q_b^{(T₈)}(0) = 74529 = 273²`. -/
theorem pion_backbone_squared : (273 : Nat) ^ 2 = 74529 := by sage

/-- The mechanism behind `Q_b^{(T₈)}(0) = 273²`: the Hecke recursion gives
    `T₈ : λ ↦ λ³ − 4λ`, so `Q_b^{(T₈)}(0) = ∏ λ_i(λ_i² − 4) = Q_b(0)·Q_b(2)·Q_b(−2)`.
    With the (Sage-verified) values `Q_b(0) = 9`, `Q_b(2) = 13 = N₊`, `Q_b(−2) = 637 =
    7²·13`, the product is `9·13·637 = 74529 = 273²` — NOT the naive `μ³` (λ↦λ²−2)
    iteration. -/
theorem qb_T8_at_zero : 9 * 13 * 637 = 74529 ∧ (637 : Nat) = 7 ^ 2 * 13 := by decide

/-- The pion backbone `273 = σ₄ − S = 278 − 5`. -/
theorem pion_backbone_value : (273 : Nat) = 278 - 5 := by sage

/-! ## 4. Twin primes bracket FCC coordination -/

/-- `K₂ = 6` sits between the twin pair `(5, 7)`; product `35 = S · b`. -/
theorem k2_twins_product : 5 * 7 = 35 := by sage

/-- `K₃ = 12` (the kissing number) sits between `(11, 13)`; product `143 = β₀ · N₊`. -/
theorem k3_twins_product : 11 * 13 = 143 := by sage

/-- `α⁻¹ = 137` is itself the lower member of a twin pair `(137, 139)`. -/
theorem alpha_twin_pair : Nat.Prime 137 ∧ Nat.Prime 139 := by native_decide

/-- `L₁₁ = 199`, the twin of the electron conductor `p_e = 197`. -/
theorem lucas_11_eq_199 : lucas 11 = 199 := by native_decide

/-- The electron conductor `197` and `L₁₁ = 199` are a twin pair (depth `11 = β₀`). -/
theorem electron_lucas_twin :
    Nat.Prime 197 ∧ Nat.Prime 199 ∧ 199 - 197 = 2 := by native_decide

/-! ## 5. Fibonacci primes at E₈ Coxeter indices -/

/-- Six of the seven nontrivial E₈ Coxeter exponents are Fibonacci-prime indices:
    `F_n` is prime for `n ∈ {7, 11, 13, 17, 23, 29}`. -/
theorem fib_coxeter_primes :
    Nat.Prime (fib 7) ∧ Nat.Prime (fib 11) ∧ Nat.Prime (fib 13)
      ∧ Nat.Prime (fib 17) ∧ Nat.Prime (fib 23) ∧ Nat.Prime (fib 29) := by native_decide

/-- The one failure: `m₆ = 19` gives `F₁₉ = 4181 = 37 · 113` (composite). -/
theorem fib_19_composite : fib 19 = 4181 ∧ 4181 = 37 * 113 := by native_decide

end Framework.Brandt
