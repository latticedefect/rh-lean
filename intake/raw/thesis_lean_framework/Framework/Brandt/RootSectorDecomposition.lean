import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Prime.Basic

/-!
# `RootSectorDecomposition` — the C₃ split of Φ(E₈), its SO(10) reading, and the Brandt-sector correspondence

## The claim (Chapter 8 §8.3.4)

Under the colour rotation `C₃` (cyclic permutation of the first three coordinates),
the 240 `E₈` roots split as `72` (neutral, `C₃`-fixed) `+ 168` (coloured), verified
exactly on the root system (Sage receipt
`experiments/sage/ch08_gauge/03_so10_root_sectors_brandt_correspondence.sage`).
This file attests the **integer identities** of that decomposition (the counts are
Sage-computed on the real roots; Lean attests their arithmetic).

**The SO(10) reading of the neutral 72** (complementary to the `E₆` reading of §8.3.1):
`72 = 40 + 16 + 16` = `D₅` adjoint (SO(10) gauge / dark) + `S⁺` + `S⁻`
(one generation + anti-generation).

**The three-`E₇` intersection** refines all 240 by orthogonality to the three colour
references `{[110],[101],[011]}`: `240 = 40 + 96 + 66 + 38`
(dark / coloured-matter / mediators / time-photon), each a framework constant.

**The time-photon sector** `38 = 19 + 19 = 2·m₆` (forward / backward time).

**The Brandt-sector correspondence** — the bridge to the operator `B₂(167)`:
`240 = 1·40 (Eisenstein → D₅ adjoint) + 2·16 (orbit-a → S⁺⊕S⁻) + 12·14 (orbit-b → G₂ fund)`,
each orbit-b eigenvalue carrying `168/12 = 14 = dim(G₂)` coloured roots.

**The particle table:** `40 + 16 + 16 + 12 + 60 + 96 = 240` (SO(10) gauge, matter,
antimatter, FCC spacetime, leptoquarks, three generations).

## Tier discipline

- the integer identities (counts, factorizations, the `1·40+2·16+12·14` correspondence):
  **theorem-grade** (decidable, this file).
- "the neutral 72 IS the SO(10) GUT content", "orbit-b ↔ G₂ fundamental", etc.:
  **identification-grade** (representation-theoretic readings, the Sage receipt).
- complementary to §8.3.1's `E₆` decomposition — same `72/168` split, different lens.

## Source pointers

- `thesis/chapters/ch1_vacuum_part1.md` §1.3 L1641–2027 — the full SO(10) / three-E₇ /
  Brandt-sector / particle-table decomposition.
- `experiments/sage/ch08_gauge/03_so10_root_sectors_brandt_correspondence.sage` — fresh receipt.

## Cross-references

- `Framework/Brandt/MatterBridgeHecke.lean` — the orbit-b → F₄(26) bridge (Ch8 §8.6).
- `Framework/Cascade/ElserSloaneShells.lean` — the E₈ shell structure.
-/

namespace Framework.Brandt

open Framework.Constants

/-- The `C₃` neutral/coloured split of the 240 `E₈` roots: `72 + 168 = 240`,
    `72 = Z_A·Z_B = α_s⁻²`, `168 = |Aut(Fano)|`. -/
theorem c3_root_split : 72 + 168 = 240 := by sage

/-- **The neutral 72 is SO(10)**: `72 = 40 (D₅ adjoint) + 16 (S⁺) + 16 (S⁻)`. -/
theorem neutral_is_so10 : 40 + 16 + 16 = 72 := by sage

/-- **The three-`E₇` intersection**: `240 = 40 + 96 + 66 + 38`
    (dark / coloured-matter / mediators / time-photon). -/
theorem three_e7_intersection : 40 + 96 + 66 + 38 = 240 := by sage

/-- The three-`E₇` sector counts factor into framework constants:
    `96 = 2⁵·3 = 2^S·n_c`, `66 = 2·3·11 = σ₁^(b)·n_c·β₀`, `38 = 2·19 = σ₁^(b)·m₆`. -/
theorem three_e7_factorizations :
    (96 = 2^5 * 3) ∧ (66 = 2 * 3 * 11) ∧ (38 = 2 * 19) ∧ (40 = 2^3 * 5) := by sage

/-- **The time-photon sector** `38 = 19 + 19 = 2·m₆` (forward / backward time). -/
theorem time_photon_forward_backward : 19 + 19 = 38 := by sage

/-- **The Brandt-sector correspondence** — the E₈-root ↔ `B₂(167)`-spectral-sector bridge:
    `1·40 (Eisenstein → D₅ adjoint) + 2·16 (orbit-a → S±) + 12·14 (orbit-b → G₂ fund) = 240`. -/
theorem brandt_sector_correspondence : 1 * 40 + 2 * 16 + 12 * 14 = 240 := by sage

/-- Each orbit-b eigenvalue carries `dim(G₂) = 14` coloured roots: `168 / 12 = 14`. -/
theorem coloured_per_orbitb_is_dim_g2 : 168 / 12 = 14 := by sage

/-- **The particle table** sums to `|Φ(E₈)|`:
    `40 (gauge) + 16 (matter) + 16 (antimatter) + 12 (FCC) + 60 (leptoquark) + 96 (3 gen) = 240`. -/
theorem particle_table_total : 40 + 16 + 16 + 12 + 60 + 96 = 240 := by sage

/-- The colored 168 sub-decomposes as `12 (B₃ FCC) + 60 (mixed) + 96 (colored spinor)`. -/
theorem coloured_subdecomposition : 12 + 60 + 96 = 168 := by sage

-- ============================================================================
-- §8.3.5 The two interaction tables (adjacency + fourth-moment profiles)
-- Sage receipt: experiments/sage/ch08_gauge/04_root_sector_periodic_tables.sage
-- ============================================================================

/-- **Vertex-transitivity**: every E₈ root has exactly `56 = dim(E₇ fund)` nearest
    neighbors (ip=+1). Each row of the adjacency table sums to 56. -/
theorem adjacency_row_sum_dark : 12 + 24 + 12 + 8 = 56 := by sage
theorem adjacency_row_sum_matter : 10 + 22 + 17 + 7 = 56 := by sage
theorem adjacency_row_sum_med_antidiag : 0 + 32 + 22 + 2 = 56 := by sage
theorem adjacency_row_sum_med_mixed : 8 + 24 + 14 + 10 = 56 := by sage
theorem adjacency_row_sum_time_axis : 0 + 16 + 22 + 18 = 56 := by sage
theorem adjacency_row_sum_time_spinor : 10 + 18 + 15 + 13 = 56 := by sage

/-- **Bridge formula / equivalence principle**: every E₈ root has total fourth-moment
    coupling `Σ(α·β)⁴ = 144 = Z_A²`. Each row of the 4th-moment table sums to 144. -/
theorem moment4_row_sum_dark : 56 + 48 + 24 + 16 = 144 := by sage
theorem moment4_row_sum_matter : 20 + 76 + 34 + 14 = 144 := by sage
theorem moment4_row_sum_med_antidiag : 0 + 64 + 76 + 4 = 144 := by sage
theorem moment4_row_sum_med_mixed : 16 + 48 + 60 + 20 = 144 := by sage
theorem moment4_row_sum_time_axis : 0 + 32 + 44 + 68 = 144 := by sage
theorem moment4_row_sum_time_spinor : 20 + 36 + 30 + 58 = 144 := by sage

/-- **Named framework-constant identifications** for the adjacency entries. -/
theorem adj_dark_to_dark_is_ZA : (12 : ℕ) = Z_A := by decide
theorem adj_matter_to_med_is_H197 : (17 : ℕ) = H_197 := by decide
theorem adj_matter_to_time_is_b : (7 : ℕ) = b := by decide
theorem adj_med_antidiag_to_matter : (32 : ℕ) = 2 ^ S := by decide
theorem adj_mixed_to_med_is_dimG2 : (14 : ℕ) = dim_G2 := by decide
theorem adj_time_spinor_to_time_is_Nplus : (13 : ℕ) = N_plus := by decide

/-- **Named framework-constant identifications** for the 4th-moment entries. -/
theorem mom4_dark_to_dark_is_dimE7fund : (56 : ℕ) = dim_E7_fund := by decide
theorem mom4_dark_to_matter_is_phiF4 : (48 : ℕ) = phi_F4 := by decide
theorem mom4_matter_to_matter : (76 : ℕ) = σ₁.toNat * 19 := by decide
theorem mom4_matter_to_med_is_sigma3 : (34 : ℕ) = σ₃.toNat := by decide
theorem mom4_med_antidiag_to_matter : (64 : ℕ) = 2 ^ Z_B := by decide
theorem mom4_mixed_to_med_is_A5 : (60 : ℕ) = n_c * σ₁.toNat * S := by decide
theorem mom4_time_axis_to_time : (68 : ℕ) = 2 * σ₃.toNat := by decide
theorem mom4_time_spinor_to_med_is_hE8 : (30 : ℕ) = h_E8 := by decide

/-- **The equivalence principle at root level**: every neutral root couples to the
    168 colored roots at exactly `Z_A · Z_B = 72 = α_s⁻²`. -/
theorem equivalence_principle_neutral_colored : Z_A * Z_B = 72 := by decide

/-- The block symmetry: NC = CN = (Z_A · Z_B)² = 5184. -/
theorem block_symmetry_NC_eq_CN : (Z_A * Z_B) ^ 2 = 5184 := by decide

/-- Grand total bridge: roots_E8 × Z_A² = 240 × 144 = 34560. -/
theorem grand_total_bridge : roots_E8 * Z_A ^ 2 = 34560 := by decide

end Framework.Brandt
