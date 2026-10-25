import Framework.Bedrock.Constants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# `ExtremalityHalf` — the extremality theorem Σ = 1/2

## The theorem

For an equal-spin Myers-Perry black hole in even dimension `d = 2k` (k ≥ 2):
- `S = ⌊(d-1)/2⌋ = k-1` independent rotation planes
- Each spin contributes `r₊²/(r₊² + a²) = 1/(d-2)` to the extremality sum
- `Σ = S/(d-2) = (k-1)/(2(k-1)) = 1/2`

The cascade dimensions `d ∈ {8, 16, 24, 32, ...}` are all even, so `Σ = 1/2` at
every rung. The 1/2 is exact at every finite even `d` — not a limit.

Under the Ihara substitution `u = q^{-s}`, the resonance circle `|u| = 1/√q`
becomes `Re(s) = 1/2`. The extremality sum `Σ = 1/2` IS the critical line
(identification-grade; the bridge is the AHH finite-spin mechanism).

## Proof structure

1. **`ratio_half`**: the core algebraic cancellation `n/(2n) = 1/2` for `n > 0`,
   proved by `field_simp` over `ℚ` — the only nontrivial step.
2. **`mpSpinCount_even`**: at even `d = 2k`, the spin count is `k-1` — by `omega`.
3. **`extremality_sum_half`**: composes (1) and (2) to get `Σ = 1/2` for all `k ≥ 2`.
4. Cascade instantiations and framework connections by `omega`/`norm_num`.

## Tier discipline

- `Σ = 1/2` for even `d`: **theorem-grade** (pure algebra, proved here).
- `S(8) = 3 = n_c`, `S(16) = 7 = b`, `S(24) = 11 = β₀`: **theorem-grade**.
- `Σ = 1/2 ⟺ Re(s) = 1/2`: **identification-grade** (requires AHH bridge).
- Odd `d` gives `Σ ≠ 1/2`: **theorem-grade** (counterexamples).

## References

- `experiments/sage/ch13_engagements/146_extremality_sum_half_all_even_d.sage`
- `experiments/sage/ch13_engagements/147_eight_routes_to_half.sage`
- `thesis_final/13_engagements_open_conclusions/chapter.md` §13.1.20
- `HANDOFF_2026_06_06.md` — "The key theorem"
-/

namespace Framework.Riemann.Extremality

open Framework.Constants

-- ============================================================================
-- A. The spin count for Myers-Perry black holes
-- ============================================================================

/-- Myers-Perry spin count: `S(d) = ⌊(d-1)/2⌋` independent rotation planes. -/
def mpSpinCount (d : ℕ) : ℕ := (d - 1) / 2

/-- At even `d = 2k` (k ≥ 1): `S = k - 1`. -/
theorem mpSpinCount_even (k : ℕ) (hk : 1 ≤ k) : mpSpinCount (2 * k) = k - 1 := by
  unfold mpSpinCount; omega

/-- At odd `d = 2k+1`: `S = k`. -/
theorem mpSpinCount_odd (k : ℕ) : mpSpinCount (2 * k + 1) = k := by
  unfold mpSpinCount; omega

-- ============================================================================
-- B. The core algebraic cancellation (theorem-grade)
-- ============================================================================

/-- **The extremality cancellation**: `n/(2n) = 1/2` for `n > 0`.

    This is the algebraic heart of the theorem — the spin count `S = k-1`
    and the dimensional factor `d-2 = 2(k-1)` share the factor `(k-1)`,
    which cancels to give exactly `1/2`. Proved by `field_simp` over `ℚ`. -/
theorem ratio_half (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) / ((2 * n : ℕ) : ℚ) = 1 / 2 := by
  have h_cast : ((2 * n : ℕ) : ℚ) = 2 * (n : ℚ) := by push_cast; ring
  rw [h_cast]
  have h_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

-- ============================================================================
-- C. The extremality theorem (theorem-grade)
-- ============================================================================

/-- **THE EXTREMALITY THEOREM.** For `k ≥ 2` (even `d = 2k ≥ 4`), the equal-spin
    Myers-Perry extremality sum is `Σ = S/(d-2) = 1/2` exactly.

    Proof: `S = k-1` (spin count at even `d`), `d-2 = 2(k-1)` (dimensional factor),
    so `Σ = (k-1)/(2(k-1)) = 1/2` by cancellation (`k ≥ 2 ⟹ k-1 ≥ 1 > 0`). -/
theorem extremality_sum_half (k : ℕ) (hk : 2 ≤ k) :
    (mpSpinCount (2 * k) : ℚ) / ((2 * k - 2 : ℕ) : ℚ) = 1 / 2 := by
  rw [mpSpinCount_even k (by omega : 1 ≤ k)]
  have h_denom : (2 * k - 2 : ℕ) = 2 * (k - 1) := by omega
  rw [h_denom]
  exact ratio_half (k - 1) (by omega : 1 ≤ k - 1)

-- ============================================================================
-- D. Cascade instantiations: the spin tower IS the framework constants
-- ============================================================================

/-- d = 8: S = 3 = n_c (the physical cell — golden extremality, 3 colors). -/
theorem cascade_d8 : mpSpinCount 8 = n_c := by unfold mpSpinCount n_c; omega

/-- d = 16: S = 7 = b (the heterotic rung — frustration prime, Fano lines). -/
theorem cascade_d16 : mpSpinCount 16 = b := by unfold mpSpinCount b; omega

/-- d = 24: S = 11 = β₀ (the Leech rung — matter prime, 1-loop QCD). -/
theorem cascade_d24 : mpSpinCount 24 = β₀ := by unfold mpSpinCount β₀; omega

/-- d = 32: S = 15 = H_167 (the echo rung — supersingular curve count). -/
theorem cascade_d32 : mpSpinCount 32 = H_167 := by unfold mpSpinCount H_167; omega

/-- Σ = 1/2 at d = 8. -/
theorem sigma_half_d8 :
    (mpSpinCount 8 : ℚ) / ((8 - 2 : ℕ) : ℚ) = 1 / 2 :=
  extremality_sum_half 4 (by omega)

/-- Σ = 1/2 at d = 16. -/
theorem sigma_half_d16 :
    (mpSpinCount 16 : ℚ) / ((16 - 2 : ℕ) : ℚ) = 1 / 2 :=
  extremality_sum_half 8 (by omega)

/-- Σ = 1/2 at d = 24. -/
theorem sigma_half_d24 :
    (mpSpinCount 24 : ℚ) / ((24 - 2 : ℕ) : ℚ) = 1 / 2 :=
  extremality_sum_half 12 (by omega)

/-- Σ = 1/2 at d = 32. -/
theorem sigma_half_d32 :
    (mpSpinCount 32 : ℚ) / ((32 - 2 : ℕ) : ℚ) = 1 / 2 :=
  extremality_sum_half 16 (by omega)

/-- Σ = 1/2 at d = 48. -/
theorem sigma_half_d48 :
    (mpSpinCount 48 : ℚ) / ((48 - 2 : ℕ) : ℚ) = 1 / 2 :=
  extremality_sum_half 24 (by omega)

-- ============================================================================
-- E. Odd-d counterexamples (Σ ≠ 1/2)
-- ============================================================================

/-- At odd d = 5: Σ = 2/3 ≠ 1/2. -/
theorem sigma_not_half_d5 :
    (mpSpinCount 5 : ℚ) / ((5 - 2 : ℕ) : ℚ) ≠ 1 / 2 := by
  unfold mpSpinCount; norm_num

/-- At odd d = 7: Σ = 3/5 ≠ 1/2. -/
theorem sigma_not_half_d7 :
    (mpSpinCount 7 : ℚ) / ((7 - 2 : ℕ) : ℚ) ≠ 1 / 2 := by
  unfold mpSpinCount; norm_num

-- ============================================================================
-- F. The backbone connection: α⁻¹ as inter-rung spin subtraction
-- ============================================================================

/-- Z_A = 4 · S(d=8) = 4 · 3 = 12 (kissing from spin). -/
theorem kissing_from_spin : 4 * mpSpinCount 8 = Z_A := by
  unfold mpSpinCount Z_A; omega

/-- α⁻¹ = (4·S₈)² − S₁₆ = 12² − 7 = 144 − 7 = 137.
    The fine-structure backbone as inter-rung spin subtraction. -/
theorem backbone_inter_rung :
    (4 * mpSpinCount 8) ^ 2 - mpSpinCount 16 = 137 := by
  unfold mpSpinCount; omega

/-- The Bekenstein quarter: 1/σ₁ = 1/4 = 1/(Z_A/n_c).
    σ₁ = Z_A / S(d=8) = 12/3 = 4 (matter Fano lines per color). -/
theorem bekenstein_from_spin : Z_A / mpSpinCount 8 = 4 := by
  unfold mpSpinCount Z_A; omega

end Framework.Riemann.Extremality
