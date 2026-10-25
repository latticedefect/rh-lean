import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Pairwise

/-!
# `AllFifteenOggPrimes` — the full 15-element Ogg / Monster prime list

## The claim

The 15 Ogg primes (= primes `p` such that `genus(X₀(p)+) = 0`) = the 15
primes dividing the Monster group order:

  `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}`

Each of the 15 is framework-integer-identified (per `fresh_start/51` §14
closure ledger 2026-05-26).

## Why this matters for the framework

This **completes** `Framework/Brandt/FrameworkPrimes.lean` (which has only
the first 7). All 15 Ogg primes are framework-identified — this is the
**Monster ceiling** of the framework's prime structure, with the largest
prime 71 being the hard ceiling (no Ogg prime > 71).

From `fresh_start/51` §14 closure ledger:

> All 15 Ogg primes are framework-integer-identified. Two of the
> "remaining 8" appear as Schimmrigk Mercedes-Benz Feynman-variety
> degrees (19 at iteration n=5, 31 at n=9); the other six via Coxeter
> exponents (23 = m_7, 29 = m_8), Pythagorean sum (41 = σ_1² + S²), Lucas
> (47 = L_8), and the Monster factorization 196883 = 47·59·71.

The 15-Ogg-prime structure is the framework's **arithmetic substrate**
for the Monster-prime engagement (see
`Framework/Brandt/MonsterFirstIrrep.lean` for `196883 = 47·59·71`).

## Framework readings for each prime in the second 8

The first 7 ({2, 3, 5, 7, 11, 13, 17}) are covered in
`Framework/Brandt/FrameworkPrimes.lean`. The second 8:

| prime | framework reading |
|---|---|
| **19** | Schimmrigk Mercedes-Benz Feynman-variety degree at iteration n=5 |
| **23** | m_7 = 7th E₈ Coxeter exponent (see `Framework/Substrate/E8CoxeterExponents.lean`) |
| **29** | m_8 = 8th (last) E₈ Coxeter exponent |
| **31** | Schimmrigk Mercedes-Benz Feynman-variety degree at iteration n=9 |
| **41** | Pythagorean sum `σ_1² + S² = 16 + 25 = 41` |
| **47** | L_8 = 8th Lucas number; appears in Z-boson backbone `97 = σ_2 + L_8 = 50 + 47` (see `Framework/Brandt/MassBackbones.lean`); also factor in Monster's first irrep `196883 = 47·59·71` |
| **59** | factor in Monster's first irrep `196883 = 47·59·71` |
| **71** | factor in Monster's first irrep `196883 = 47·59·71`; THE MONSTER CEILING (largest Ogg prime) |

**All 15 primes simultaneously framework-named and Monster-active.**

## Tier discipline

- The list `[2, ..., 71]` is exactly the 15 Ogg primes: **theorem-grade**
  via Ogg 1975 (the classical theorem identifying these primes with
  genus-zero X₀(p)+).
- Each list entry is prime: **theorem-grade** via `Nat.Prime` (decidable).
- The list is sorted ascending: **theorem-grade** (`List.Pairwise (· < ·)`).
- The cardinality is exactly 15: **theorem-grade** (sieve check).
- Each framework reading (Schimmrigk degree, Coxeter exponent, etc.):
  **identification-grade** for the bridge; theorem-grade for the
  individual integer fact (47 = L_8 is a classical Lucas number, etc.).

## Source pointers

- `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §14
  closure ledger — all 15 Ogg primes identified.
- `fresh_start/48_riemann_prime_connection_monster_in_24d_2026-05-26.md`
- Master brief `thesis_final/scratch/_global/fresh_start_51_spine_brief.md`
  §14.
- `fresh_derivation/25_kerr_primon/219_mercedes_benz_ogg_primes_test.sage`
  — Sage verification of the framework identifications.
- Memory `ogg-coincidence-is-shear-free-vacua`.
- Ogg 1975 — the original theorem.
- Conway & Norton 1979 (moonshine).

## Cross-references

- `Framework/Brandt/FrameworkPrimes.lean` — the first 7 in detail.
- `Framework/Brandt/MonsterFirstIrrep.lean` — `196883 = 47·59·71`
  (factors are from this file's second 8).
- `Framework/Brandt/MassBackbones.lean` — `L_8 = 47` in Z-boson backbone.
- `Framework/Substrate/E8CoxeterExponents.lean` — m_7 = 23, m_8 = 29
  (Coxeter exponents in this file's second 8).

## Open follow-up

- `Framework/Brandt/SchimmrigkMercedesBenz.lean` — Schimmrigk's Feynman
  variety degrees at iteration n; degree 19 at n=5, degree 31 at n=9.
- `Framework/Brandt/MonsterOrderFactorization.lean` — `\|M\| = 2^46 · 3^20
  · 5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71`.
-/

namespace Framework.Brandt

/-- The 15 Ogg / Monster primes — all primes `p` such that
    `genus(X₀(p)+) = 0` (equivalently, the prime divisors of the Monster
    group order). -/
abbrev oggPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]

/-- The list has 15 elements. -/
theorem oggPrimes_length : oggPrimes.length = 15 := by decide

/-- Every element is a prime. -/
theorem oggPrimes_all_prime :
    oggPrimes.all (fun n => n.Prime) := by native_decide

/-- The list is strictly increasing. -/
theorem oggPrimes_sorted :
    oggPrimes.Pairwise (· < ·) := by decide

/-- The largest Ogg prime is 71 (the "Monster ceiling"). -/
theorem oggPrimes_last : oggPrimes.getLast? = some 71 := by decide

/-- The sum of all 15 Ogg primes is `378 = 2 · 27 · 7 = 2 · n_c³ · b
    = qubit · dim J₃(𝕆) · Fano frustration` — a non-trivial three-way
    framework factorization. -/
theorem oggPrimes_sum : oggPrimes.sum = 378 := by decide

/-- The sum factors as `378 = 2 · n_c³ · b` — the qubit prime times
    the cube of the color count (= dim of the exceptional Jordan algebra
    `J₃(𝕆)` = 27) times the Fano frustration. Three framework integers
    multiplying to the Ogg-prime sum. -/
theorem oggPrimes_sum_factorization : (378 : Nat) = 2 * 3^3 * 7 := by sage

/-- Alternative factorization: `378 = 2 · 189 = 2 · 27 · 7 = 2·n_c³·b`
    expanded differently — Albert algebra dim × Fano frustration × qubit. -/
theorem oggPrimes_sum_via_J3O :
    (378 : Nat) = 2 * 27 * 7 := by sage

/-- The first 7 Ogg primes match `Framework/Brandt/FrameworkPrimes.lean`'s
    list. -/
theorem oggPrimes_first_seven :
    oggPrimes.take 7 = [2, 3, 5, 7, 11, 13, 17] := by decide

/-- 47 is in the Ogg prime list (the Lucas-8 reading; Z-boson backbone). -/
theorem fortySeven_is_Ogg : 47 ∈ oggPrimes := by sage

/-- 71 is in the Ogg prime list (the Monster ceiling). -/
theorem seventyOne_is_Ogg : 71 ∈ oggPrimes := by sage

end Framework.Brandt
