import Framework.Bedrock.Constants
import LeanSage

/-!
# `E8H4GoldenFold` — the 8D jitterbug: E₈ → H₄ ⊕ φH₄ (fresh_start/16, 21)

## The claim

The Fuller jitterbug (cuboctahedron ⇄ icosahedron) is the 3D bottom rung of a ladder; its
genuine 8D analogue is the **golden folding of E₈ into two 600-cells**, `E₈ → H₄ ⊕ φH₄`
(Dechant, Koca). This file formalizes the integer fingerprints of that fold:

1. **Shared Coxeter number 30.** `h(E₈) = 240/8 = 30` and `h(H₄) = 120/4 = 30` — E₈ and the
   600-cell (H₄) share the same Coxeter number, which is what lets E₈ fold onto H₄.
2. **H₄ exponents ⊂ E₈ exponents.** The H₄ exponents `{1, 11, 19, 29}` are a subset of the E₈
   exponents `{1, 7, 11, 13, 17, 19, 23, 29}` (`Substrate/E8CoxeterExponents.lean`).
3. **The Galois swap is multiplication by b = 7 mod 30.** The complement `{7, 13, 17, 23}` (the
   φ-conjugate second 600-cell) is the image of the H₄ exponents under `m ↦ 7m (mod 30)`:
   `7·1 ≡ 7`, `7·11 ≡ 17`, `7·19 ≡ 13`, `7·29 ≡ 23 (mod 30)`. The multiplier is exactly the
   Fano frustration `b = 7` of `α⁻¹ = 144 − 7` — a flagged cross-link (`fresh_start/16` §4
   marks it "not yet claimed causal").

This is the same golden fold as the Elser-Sloane projection of `Cascade/ElserSloaneShells.lean`
(the 240 roots → shells {24,24,144,24,24}), seen via the H₄/600-cell exponent structure.

## Tier discipline

- The integer identities (`decide`): **theorem-grade**.
- "E₈ → H₄ ⊕ φH₄ is the 8D jitterbug" and the shared-h₃₀ fold: **theorem-grade** as Lie theory
  (Dechant 2013, Koca; the icosian/Clifford E₈↔H₄ construction).
- The multiplier `7 = b` being *causal* for `α⁻¹ = 144 − 7`: **open/identification** — a flagged
  coincidence to test, not a derivation (`open:e8h4-galois-multiplier-is-b`).

## Source pointers

- `fresh_start/16_jitterbug_137_golden_and_8D_2026-05-23.md` §4 — E₈→H₄+φH₄, shared h=30,
  exponent subset, the 7m mod 30 swap.
- `fresh_start/21_jitterbug_alpha_crystallographic_2026-05-23.md` §3.7 — the 3D→4D→8D jitterbug
  ladder (cuboctahedron/24-cell/E₈ vs icosahedron/600-cell/H₄).
- Dechant 2013 (icosians/E₈↔H₄), Koca (E₈/H₄ quasicrystals).

## Cross-references

- `Framework/Substrate/E8CoxeterExponents.lean` — `{1,7,11,13,17,19,23,29}` (the full E₈ set).
- `Framework/Cascade/ElserSloaneShells.lean` — the E₈ → FCC golden projection shells.
- `Framework/Cascade/DimensionalTower.lean` — the 4k−1 / 4k spin/vertex tower.
-/

namespace Framework.Cascade

/-- Shared Coxeter number: `h(E₈) = 240/8 = 30 = 120/4 = h(H₄)`. The 600-cell and E₈ share the
    Coxeter number, the algebraic condition for the golden fold E₈ → H₄ ⊕ φH₄. -/
theorem e8_h4_shared_coxeter : (240 / 8 = 30) ∧ (120 / 4 = 30) := by
  decide

/-- The H₄ exponents `{1, 11, 19, 29}` are a subset of the E₈ exponents. -/
theorem h4_exponents_subset_e8 :
    (1 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) ∧
    (11 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) ∧
    (19 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) ∧
    (29 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) := by
  decide

/-- **The Galois swap is `× b (mod h)`.** Multiplying the H₄ exponents `{1,11,19,29}` by the Fano
    frustration `b = 7` modulo the Coxeter number `30` gives exactly the complementary set
    `{7, 17, 13, 23}` — the φ-conjugate second 600-cell. The multiplier is the same `b = 7` as in
    `α⁻¹ = 144 − 7`. -/
theorem galois_swap_by_b_mod_30 :
    (7 * 1) % 30 = 7 ∧ (7 * 11) % 30 = 17 ∧ (7 * 19) % 30 = 13 ∧ (7 * 29) % 30 = 23 := by
  decide

end Framework.Cascade
