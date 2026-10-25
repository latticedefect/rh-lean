import Framework.Bedrock.Constants
import LeanSage

/-!
# `MonsterPrimesWeb` — the three Monster primes {47, 59, 71} tag three sectors

## The claim

The Monster's first irreducible representation has dimension `196883 = 47·59·71`,
and these three primes — the three *largest* of the 15 Ogg/supersingular primes —
each tag a **distinct** framework sector (Ch 13 §13.1.4, `view:monster-primes-tag-sectors`).
This module attests the cheap integer identities of the three taggings; the elliptic-curve
data (`a₁₇(E₁₉₇) = −8`, `a₅₉(E₁₉₇) = 0`) is Sage-computed and Wolfram-cross-checked in
`experiments/sage/ch13_engagements/04_monster_primes_web.sage`.

  47 — THERMAL.   `a₁₇² − 17 = 64 − 17 = 47 = L₈`; mirror `214 − 47 = 167 = p_α`.
  59 — BINDING.   `a₅₉ = 0` (supersingular) ⇒ `#E₁₉₇(𝔽₅₉) = 60 = 5·12 = S·Z_A = |A₅|`.
  71 — STRONG.    `71 = α_s⁻² − 1 = 72 − 1`; `3·71 = 213 = 214 − 1` (alt dark-energy depth,
                  the `−1` = McKay `196884 = 196883 + 1`).

## Tier

- The integer relations below (`decide`): **theorem-grade**.
- `a₁₇ = −8`, `a₅₉ = 0`, `dim(Monster irrep) = 196883`, `α_s² = 1/72`: **computation-grade**
  (Sage/standard), entering here as named constants.
- "each prime tags a sector" is **identification-grade**; the Monster-as-symmetry reading
  is **retracted** (registry R5) — the theorem is Ogg genus-0 containment (Ch 13 §13.1.4).

## Cross-references

- `experiments/sage/ch13_engagements/04_monster_primes_web.sage` — the receipt.
- `Framework/Brandt/MonsterFirstIrrep.lean` — `196883 = 47·59·71`.
- `Framework/Brandt/CoxeterFrobenius.lean` — `sym2_at_17_is_L8` (47), `e197_at_59_supersingular` (60).
- `Framework/Cascade/ThermalShellDepth.lean` — `mirror_span_is_alpha_prime` (214−47=167).
- `Framework/Substrate/LucasFibonacciFramework.lean` — `lucas_8_eq_47`.
-/

namespace Framework.Cascade

/-- `196883 = 47 · 59 · 71` — the Monster's first irrep; the three factors are the three
    largest Ogg/supersingular primes. -/
theorem monster_irrep_factorization : (196883 : Nat) = 47 * 59 * 71 := by sage

/-! ### 47 — thermal -/

/-- `a₁₇(E₁₉₇)² − 17 = (−8)² − 17 = 47 = L₈` (Sym² at the electron Coxeter exponent 17). -/
theorem prime47_thermal_sym2 : (64 : Nat) - 17 = 47 := by sage

/-- The thermal/gravity mirror about the electron: `214 − 47 = 167 = p_α`. -/
theorem prime47_thermal_mirror : (214 : Nat) - 47 = 167 := by sage

/-! ### 59 — binding -/

/-- `a₅₉(E₁₉₇) = 0` (supersingular) ⇒ `#E₁₉₇(𝔽₅₉) = 59 + 1 − 0 = 60 = 5·12 = S·Z_A` (the
    icosahedral order `|A₅|`). -/
theorem prime59_binding_point_count : (59 : Nat) + 1 - 0 = 60 ∧ (60 : Nat) = 5 * 12 := by sage

/-! ### 71 — strong / cosmological (the genuinely new identities) -/

/-- `71 = α_s⁻² − 1 = 72 − 1` (with `α_s² = 1/72`). -/
theorem prime71_strong_alpha_s : (72 : Nat) - 1 = 71 := by sage

/-- `3 · 71 = 213 = 214 − 1` — the alternative dark-energy depth `n_c · 71`, the `−1`
    matching McKay's `196884 = 196883 + 1`. -/
theorem prime71_dark_energy_depth : (3 : Nat) * 71 = 213 ∧ (213 : Nat) = 214 - 1 := by sage

/-- McKay's Eisenstein/Goldstone shift `196884 = 196883 + 1` (the `j`-function `q¹`
    coefficient = Monster first irrep + the trivial rep). -/
theorem mckay_shift : (196884 : Nat) = 196883 + 1 := by sage

end Framework.Cascade
