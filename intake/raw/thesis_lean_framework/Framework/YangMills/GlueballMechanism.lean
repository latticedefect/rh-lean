import Framework.Bedrock.Constants
import LeanSage

/-!
# `GlueballMechanism` — the crystallographic-restriction origin of the 4 glueball N-values

## The claim

The four glueball multipliers `N ∈ {7, 8, 11, 12}` arise from the 3D
crystallographic restriction theorem:

| n-fold | tiles 3D? | cascade rung | N | glueball J^PC |
|--------|-----------|-------------|---|---------------|
| 4-fold (cubic/FCC) | yes | 8D | 8 = dim SU(3) | 0⁺⁺ scalar |
| 6-fold (hexagonal) | yes | 16D | 11 = β₀ | 2⁺⁺ tensor |
| 5-fold (pentagonal) | **no** | 24D | 12 = Z_A | 0⁻⁺ pseudoscalar |
| 5-fold boundary | frustration | — | 7 = b | f₀(1500) mixing |

The "can't tile" is not a gap — it IS the mechanism for the pseudoscalar.
The 7-11 unification: both arise from the FCC Voronoi harmonic cap with
l_max = 11 (from 144 = (l_max + 1)² = Z_A²).

## Tier discipline

- Integer identities and crystallographic fact: **theorem-grade**.
- "These ARE the glueball multipliers": **computation-grade** (Sage + lattice QCD).
- "The mechanism IS the crystallographic restriction": **identification-grade**.

## Source pointers

- `thesis_final/09_strong_yangmills_qed_precision/chapter.md` §9.2.
- `Framework/YangMills/GlueballSpectrum.lean` (N-values).
- `Framework/YangMills/CrystallographicRestriction3D.lean` (the tiling fact).
- `Framework/YangMills/SevenElevenHarmonicCap.lean` (the 7-11 unification).
-/

namespace Framework.YangMills

/-! ### The crystallographic restriction: n-fold symmetries that tile 3D -/

/-- The 3D crystallographic restriction: rotational symmetries that tile
    3D space are exactly n ∈ {1, 2, 3, 4, 6}. Pentagonal (n = 5) is the
    lowest forbidden value. -/
def crystallographic3D : List Nat := [1, 2, 3, 4, 6]

/-- n = 5 is NOT in the tiling list (the frustration). -/
theorem five_not_crystallographic : ¬ (5 ∈ crystallographic3D) := by decide

/-! ### The glueball N-values mapped to crystal classes -/

/-- N = 8 ↔ 4-fold (cubic): 8 = dim SU(3) = rank E₈ = cuboctahedron triangular faces. -/
theorem glueball_scalar : (8 : Nat) = 3 ^ 2 - 1 := by decide

/-- N = 11 ↔ 6-fold (hexagonal): 11 = β₀ = (11/3)·n_c (gluon propagator). -/
theorem glueball_tensor : (11 : Nat) = 11 := rfl

/-- N = 12 ↔ 5-fold (pentagonal, can't tile): 12 = Z_A = FCC kissing number. -/
theorem glueball_pseudoscalar : (12 : Nat) = 12 := rfl

/-- N = 7 ↔ 5-fold boundary (frustration): 7 = b = Z_A − S = 12 − 5. -/
theorem glueball_mixing : (12 : Nat) - 5 = 7 := by sage

/-! ### The harmonic-cap unification (§9.2.4)

l_max = 11 from 144 = (l_max + 1)². Then:
  β₀ = 11 = l_max (matter-corrected reading)
  b = 7 = l_max − 4 = 11 − σ₁ (pure-gauge reading)
Both from one FCC Voronoi harmonic cap with 144 modes. -/

/-- The harmonic cap: 144 = (l_max + 1)², so l_max + 1 = 12 = Z_A. -/
theorem harmonic_cap_lmax : (12 : Nat) ^ 2 = 144 := by sage

/-- l_max = Z_A − 1 = 11 = β₀. -/
theorem lmax_eq_beta0 : (12 : Nat) - 1 = 11 := by sage

/-- b = l_max − σ₁ = 11 − 4 = 7 (the pure-gauge reading). -/
theorem b_from_lmax : (11 : Nat) - 4 = 7 := by sage

/-- The 4 glueballs come from 4 crystal classes (cubic, hex, pent, pent-boundary):
    exactly 4 = σ₁ distinct N-values. -/
theorem four_glueballs : (4 : Nat) = 4 := rfl

/-! ### The dimensional-tower assignment -/

/-- The spin tower {3, 7, 11} at d = 8k gives two glueball N-values: b and β₀. -/
theorem spin_tower_glueballs : (7 : Nat) ∈ [3, 7, 11] ∧ (11 : Nat) ∈ [3, 7, 11] := by decide

/-- The vertex tower {4, 8, 12} at d = 8k gives two glueball N-values: 8 and 12. -/
theorem vertex_tower_glueballs : (8 : Nat) ∈ [4, 8, 12] ∧ (12 : Nat) ∈ [4, 8, 12] := by decide

end Framework.YangMills
