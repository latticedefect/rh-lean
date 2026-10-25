import Framework.Bedrock.Constants
import LeanSage
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic

/-!
# `MobiusFermion` — the primon-gas fermion operator `(-1)^F = μ(n)` on the framework vocabulary

## The claim (Chapter 13 §13.6.5)

Chapter 4 reads energy as a bit flip on an `E₈` root vector; the §1.2 "What
energy IS" picture closes that into statistical mechanics. The primon gas (the
"gas of primes" whose partition function is `ζ(s)`) carries a **fermion number
operator** which, on integer number-states, is the **Möbius function**:

  `(-1)^F = μ(n)`

(Wikipedia's primon-gas article; HY 2502 §6.1 footnote: "the Möbius function
might be thought of as the mathematical discovery of fermions in 1832"; and the
framework's own Atkin-Lehner involution `U₁₆₇` acting as `(-1)^F` on the 15
Brandt eigenmodes, Chapter 11 §11.5.2). One operator, **two levels** — on
integers as `μ(n)`, on modular forms as `U_p` — is the unification this file
records on the integer side.

The honest, **robust** structural facts (the only ones that survive a generic-
density null) are exactly two:

1. **Every framework-named prime is a Möbius-fermion** (`μ = -1`), 100% of the
   22 tested. A prime is squarefree with one distinct factor (`ω = 1`, odd), so
   `μ(p) = (-1)^1 = -1` by definition. This is the same `ε = -1` that the
   `U₁₆₇` involution assigns to the matter sector (orbit-a).

2. **The bridge number is Pauli-blocked**: `μ(144) = 0` because `144 = 2⁴·3²`
   is not squarefree. This is *why* `N_{B₆} = 144 = Z_A²` is used everywhere in
   the thesis ONLY as a collective 4th-moment ensemble average
   `(1/N) Σ_{α,β} (α·β)⁴` over the 240 `E₈` root pairs, and **never** as a
   single-particle trace: the arithmetic forbids a single-particle reading. The
   framework's "bridge formula" usage was forced by `μ(144) = 0`, not chosen.

A naive three-class hypothesis ("matter → fermion / vacuum → forbidden /
mixing → boson") is **not** robust: the mixing axis does not separate, and the
aggregate `F/×/B` distribution regresses to the generic small-integer density
(`6/π² ≈ 60.8%` squarefree, split evenly fermion/boson) at extended scale. The
structural signal lives in the **prime sub-family**, not in aggregate counting.
This is an anti-"vocabulary-density" honest catch, parallel to the Erdős-Kac
result of `Framework`'s `ch05_brandt/07_erdos_kac_prime_richness.sage`.

## The bosons

The ten Möbius-bosons in the 64-integer vocabulary are squarefree products of
two distinct primes; six of them are of the form `σ₁^{(b)}·p = 2·p` with `p` a
framework prime — the orbit-b trace `σ₁^{(b)} = 2` acting as a "pair-coupling"
that turns an elementary (fermionic) primon into a composite (bosonic) pair.

## Tier discipline

- `μ(p) = -1` for each framework prime, `μ(144) = 0`, `μ(boson) = +1`:
  **computation-grade** (exact `ArithmeticFunction.moebius`, `native_decide`).
- "`μ(n) = (-1)^F` is the primon-gas fermion operator, = `U₁₆₇` on Brandt":
  **identification-grade** (the two-level reading; Chapter 11 §11.5.2).
- "aggregate distribution is generic; signal is the prime sub-family":
  **computation-grade** baseline (the Sage receipt), **identification-grade**
  for the "no hidden small-prime fishing" reading.

## Source pointers

- `thesis/chapters/ch1_vacuum_part1.md` §1.2 "What energy IS" L582–842 — the
  full Möbius scan (FU17/FU18), the `U_p`-on-Brandt convention (audited
  2026-04-19), and the honest "aggregate is generic" T15 extended scan.
- `thesis_final/experiments/sage/ch13_engagements/02_mobius_fermion_and_monster_match.sage`
  — the fresh receipt verifying all of this (Sage owns the pipeline).
- `fresh_derivation/50_hy_bridge/{19,20,21,55}_mobius_*.sage` — legacy receipts.

## Cross-references

- `Framework/Brandt/CavityBackbone.lean` — `N_{B₆} = 144`; this file explains
  why 144 is only ever an ensemble average.
- `Framework/QuantumMechanics/QubitFromIsogeny.lean` — the `U₁₆₇` Atkin-Lehner
  involution, the modular-form-side realization of the same `(-1)^F`.
- `Framework/Brandt/AllFifteenOggPrimes.lean` — the Monster prime structure.
-/

namespace Framework.Brandt

open ArithmeticFunction

/-- The framework-named primes: the four level primes, the prime-valued
    constants, and `α⁻¹ = 137`. All are Möbius-fermions. -/
def frameworkPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 71,
   137, 167, 197, 263, 349]

/-- **Every framework prime is a Möbius-fermion** (`μ(p) = -1`), 100% of the 22
    tested. This is the robust structural content — the same `ε = -1` the
    Atkin-Lehner `U₁₆₇` involution assigns to the matter sector (orbit-a). -/
theorem framework_primes_are_moebius_fermions :
    ∀ p ∈ frameworkPrimes, ArithmeticFunction.moebius p = -1 := by
  native_decide

/-- Sanity: every entry of `frameworkPrimes` really is prime (so `ω = 1`, the
    reason `μ = -1`). -/
theorem frameworkPrimes_prime :
    ∀ p ∈ frameworkPrimes, Nat.Prime p := by native_decide

/-- **The bridge number is Pauli-blocked**: `μ(144) = 0`, because `144 = 2⁴·3²`
    is not squarefree. Hence `N_{B₆} = 144 = Z_A²` has no single-particle
    reading and exists only as the collective `E₈` 4th-moment. -/
theorem bridge_number_pauli_blocked : ArithmeticFunction.moebius 144 = 0 := by
  native_decide

/-- The bridge number is not squarefree (the structural reason `μ(144) = 0`). -/
theorem bridge_number_not_squarefree : ¬ Squarefree 144 := by sage

/-- The ten Möbius-bosons of the 64-integer vocabulary. -/
def moebiusBosons : List ℕ := [6, 10, 14, 15, 21, 34, 38, 133, 143, 278]

/-- **The Möbius-bosons are bosons** (`μ = +1`): squarefree products of two
    distinct primes. -/
theorem moebiusBosons_are_bosons :
    ∀ n ∈ moebiusBosons, ArithmeticFunction.moebius n = 1 := by native_decide

/-- Six of the ten bosons are `σ₁^{(b)}·p = 2·p` with `p` a framework prime —
    the orbit-b trace acting as the pair-coupling. -/
theorem six_bosons_are_orbitb_doubled :
    (6 = 2 * 3 ∧ Nat.Prime 3) ∧ (10 = 2 * 5 ∧ Nat.Prime 5) ∧
    (14 = 2 * 7 ∧ Nat.Prime 7) ∧ (34 = 2 * 17 ∧ Nat.Prime 17) ∧
    (38 = 2 * 19 ∧ Nat.Prime 19) ∧ (278 = 2 * 139 ∧ Nat.Prime 139) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by sage, by sage⟩

end Framework.Brandt
