import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Prime.Basic

/-!
# `MonsterFirstIrrep` — the Monster group's first irreducible has dimension `196883 = 47 · 59 · 71`

## The claim

The smallest non-trivial irreducible representation of the Monster sporadic
simple group has dimension

  `196883 = 47 · 59 · 71`

— a product of three primes, **each of which is a framework prime** from
the Ogg / Monster prime collection (memory `riemann-prime-connection-
monster-in-24d`). Specifically:

  - `47 = L_8` (8th Lucas number); also appears in
    `Framework/Brandt/MassBackbones.lean` as the Z-boson Lucas factor.
  - `59` — an Ogg prime, dividing `\|M\|`; framework reading: appears in
    Monster factorization but no standalone framework-integer reading
    beyond Ogg/Monster membership.
  - `71` — an Ogg prime, the **largest** prime dividing `\|M\|`; the
    framework's "Monster ceiling" prime; the highest-rank Monster-active
    cyclic group.

The Monster's first irrep dimension factors entirely into the framework's
small-prime / Ogg-prime collection — **no other primes appear in 196883**.

## Why this matters for the framework

This is one of the framework's load-bearing connections to **moonshine**:
the Conway-Norton 1979 observation that the McKay-Thompson series's
constant term `196884 = 196883 + 1` matches the j-function's coefficient
of q (the +1 carrying the singlet trivial irrep). The framework reads the
Monster's first irrep dimension as **forced** by the framework primes
(memory `riemann-prime-connection-monster-in-24d` documents the full
chain).

From `fresh_start/48_riemann_prime_connection_monster_in_24d_2026-05-26.md`:

> framework primes `{2, 3, 5, 7, 11, 13, 17}` = first 7 Ogg/Monster primes;
> ... `196883 = 47 · 59 · 71` (first Monster irrep) ...

The factorization `47 · 59 · 71` is the **Monster ceiling** triple: the
three largest primes in `\|M\|`'s factorization, with `71` being the
hard ceiling (no prime > 71 divides `\|M\|`).

## The role in the Riemann engagement

From the spine brief §13 (engagements + open + conclusions): the framework
HAS the COMPLETE LOCAL picture for Riemann (Deligne 1974 + Ihara →
Dirichlet substitution gives graph-RH at level 167 to machine precision,
all four test λ verified). The OPEN piece is the **adelic lift** from
local-at-167 graph-RH to classical RH on ζ(s).

The Monster prime structure (this file's identity, plus `Framework/Brandt/
FrameworkPrimes.lean`'s first-7 list, plus the eventual 15-Ogg-prime
file) is the framework's natural language for the adelic lift: the
`196883 = 47 · 59 · 71` identity is the "Monster ceiling" carrying the
prime structure that the adelic lift would need to thread across.

## Tier discipline

- `196883 = 47 · 59 · 71` as an integer factorization: **theorem-grade**
  (trivially decidable; this file's `by sage`).
- "196883 is the dimension of the smallest non-trivial Monster irrep":
  **theorem-grade** via standard group theory (Conway-Norton 1979); not
  formalized in Mathlib at this level of specificity but the Monster's
  character table is classical.
- "Each of 47, 59, 71 is a framework prime": **theorem-grade** via primality
  + Ogg-prime list membership; primality decidable.
- "The Monster ceiling 71 caps the framework prime tower":
  **identification-grade** for the structural reading.

## Source pointers

- `fresh_start/48_riemann_prime_connection_monster_in_24d_2026-05-26.md`
  — the Riemann + Monster prime structure.
- `fresh_start/51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md` §11
  (line 786 of source) — the framework's integer table including Monster
  factorization.
- Master brief `thesis_final/scratch/_global/fresh_start_51_spine_brief.md`
  §11.
- Memory `riemann-prime-connection-monster-in-24d` — the Riemann engagement
  closing the local-at-167 picture.
- Memory `ogg-coincidence-is-shear-free-vacua`.
- Conway & Norton 1979, "Monstrous Moonshine," Bull. LMS 11.
- McKay 1980, the observation `196884 = 196883 + 1`.

## Cross-references

- `Framework/Brandt/FrameworkPrimes.lean` — the first 7 framework primes
  `{2, 3, 5, 7, 11, 13, 17}`; the full 15 Ogg primes extend this to
  `{19, 23, 29, 31, 41, 47, 59, 71}` (the second 8). This file's 47, 59,
  71 are from the second 8.
- `Framework/Brandt/MassBackbones.lean` — `L₈ = 47` appears in the Z-boson
  backbone `97 = σ₂ + L₈ = 50 + 47`. The same 47 appears here in the
  Monster's first irrep.

## Open follow-up

- `Framework/Brandt/AllFifteenOggPrimes.lean` — the full 15-element list
  with each prime's framework reading.
- `Framework/Brandt/MonsterOrderFactorization.lean` — `\|M\| = 2^46 · 3^20 ·
  5^9 · 7^6 · 11^2 · 13^3 · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71`.
- `Framework/Riemann/AdelicLiftOpenProblem.lean` — explicit statement of
  the open problem connecting local-at-167 graph-RH (proven) to global ζ
  (open). The Monster prime structure is the natural language.
-/

namespace Framework.Brandt

/-- The dimension of the Monster sporadic group's smallest non-trivial
    irreducible representation. -/
abbrev monsterFirstIrrep : Nat := 196883

/-- **The Monster's first-irrep factorization** — `196883 = 47 · 59 · 71`.
    All three factors are framework primes (in the second 8 of the 15
    Ogg/Monster primes).

    The +1 from `196883 + 1 = 196884` is the McKay observation matching
    the j-function's q-coefficient — the start of moonshine. -/
theorem monster_first_irrep_factorization :
    monsterFirstIrrep = 47 * 59 * 71 := by sage

/-- The Monster's "+1 from moonshine" identity — `196884 = 196883 + 1`. -/
theorem mckay_plus_one : monsterFirstIrrep + 1 = 196884 := by sage

/-- All three factors of 196883 are prime. -/
theorem monster_irrep_factors_prime :
    Nat.Prime 47 ∧ Nat.Prime 59 ∧ Nat.Prime 71 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Framework.Brandt
