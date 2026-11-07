-- VENDORED from intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean@a2aecd06 (whole file; commit a2aecd06, finite-field RH for the Klein quartic and Bolza curve (decide +kernel data)): the module laid out at Gate A as Plans.Nov02.PointCounts, minus the
-- declarations frozen in ['Def_RH_Triangle_PointCounts'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_PointCounts

/-!
# RH for curves, computational rung: point counts and the Hasse–Weil bound (2026-11-02)

Tom's (2,3,n) ladder.  Two curves, by explicit finite point counts over `ZMod p`, all checked by the kernel
(`decide +kernel`).

* **Klein quartic** `K : x³y + y³z + z³x = 0` in `ℙ²`, genus 3, good reduction away from `p = 7` (classical; not
  re-proved here).
  `kleinCount p` counts projective points via the normal-form representatives `[1:y:z]`, `[0:1:z]`, `[0:0:1]`.
  `kleinCone_eq` double-checks the normalisation: the number of nonzero solutions in `𝔽_p³` is `(p-1) * kleinCount p`.
* **Bolza surface** `B : y² = x⁵ − x`, genus 2, good reduction iff `p` is odd (disc of `x⁵ − x` is `±2^8`).
  The smooth projective model has exactly one point at infinity (odd degree), which is `𝔽_p`-rational, so
  `#B(𝔽_{p^k}) = #{(x,y) : y² = x⁵ − x} + 1`.  `bolzaCount p` is that sum over `ZMod p`; `bolzaCount2 p n` is the same
  count over `𝔽_{p²} = 𝔽_p[i]/(i² − n)` for `n` a non-residue (`nonres_*` prove the non-residue claim).

The Hasse–Weil bound `|p + 1 − N| ≤ 2g√p` is stated as the integer inequality `(p + 1 − N)² ≤ 4 g² p`.
For genus 2 we also pass from `N₁, N₂` to the numerator `L(T) = 1 − e₁T + e₂T² − p e₁T³ + p²T⁴` of the zeta function and
check, in integers, the exact condition that all four inverse roots have absolute value `√p` (`weil2_ok`).

What is NOT proved here: that `Z(C,T)` has the shape `L(T)/((1−T)(1−pT))` (rationality, Weil), and that the
displayed point sets are the `𝔽_p`-points of the scheme; this file is arithmetic on the explicit models.
-/

namespace RH.RHCurves

open Finset

/-! ## Klein quartic -/










theorem kleinCount_2_vendored : kleinCount 2 = 3 := by decide +kernel
theorem kleinCount_3_vendored : kleinCount 3 = 4 := by decide +kernel
theorem kleinCount_5_vendored : kleinCount 5 = 6 := by decide +kernel
theorem kleinCount_11_vendored : kleinCount 11 = 12 := by decide +kernel
theorem kleinCount_13_vendored : kleinCount 13 = 14 := by decide +kernel
theorem kleinCount_17_vendored : kleinCount 17 = 18 := by decide +kernel
theorem kleinCount_19_vendored : kleinCount 19 = 20 := by decide +kernel
theorem kleinCount_23_vendored : kleinCount 23 = 24 := by decide +kernel
theorem kleinCount_29_vendored : kleinCount 29 = 24 := by decide +kernel
theorem kleinCount_31_vendored : kleinCount 31 = 32 := by decide +kernel
/-- Bad prime, for the record (singular fibre, not a genus-3 count). -/
theorem kleinCount_7_vendored : kleinCount 7 = 8 := by decide +kernel

/-- The normalisation check: cone count `= (p - 1) ·` projective count (good primes ≤ 13). -/
theorem kleinCone_eq_2_vendored : kleinCone 2 = (2 - 1) * kleinCount 2 := by decide +kernel
theorem kleinCone_eq_3_vendored : kleinCone 3 = (3 - 1) * kleinCount 3 := by decide +kernel
theorem kleinCone_eq_5_vendored : kleinCone 5 = (5 - 1) * kleinCount 5 := by decide +kernel
theorem kleinCone_eq_11_vendored : kleinCone 11 = (11 - 1) * kleinCount 11 := by decide +kernel
theorem kleinCone_eq_13_vendored : kleinCone 13 = (13 - 1) * kleinCount 13 := by decide +kernel

/-- Hasse–Weil for the Klein quartic (genus 3): `(p + 1 − N)² ≤ 36 p`, good primes `p ≤ 31`. -/
theorem klein_hasse_weil_counts_vendored :
    ((2 : ℤ) + 1 - kleinCount 2) ^ 2 ≤ 4 * 3 ^ 2 * 2 ∧
    ((3 : ℤ) + 1 - kleinCount 3) ^ 2 ≤ 4 * 3 ^ 2 * 3 ∧
    ((5 : ℤ) + 1 - kleinCount 5) ^ 2 ≤ 4 * 3 ^ 2 * 5 ∧
    ((11 : ℤ) + 1 - kleinCount 11) ^ 2 ≤ 4 * 3 ^ 2 * 11 ∧
    ((13 : ℤ) + 1 - kleinCount 13) ^ 2 ≤ 4 * 3 ^ 2 * 13 ∧
    ((17 : ℤ) + 1 - kleinCount 17) ^ 2 ≤ 4 * 3 ^ 2 * 17 ∧
    ((19 : ℤ) + 1 - kleinCount 19) ^ 2 ≤ 4 * 3 ^ 2 * 19 ∧
    ((23 : ℤ) + 1 - kleinCount 23) ^ 2 ≤ 4 * 3 ^ 2 * 23 ∧
    ((29 : ℤ) + 1 - kleinCount 29) ^ 2 ≤ 4 * 3 ^ 2 * 29 ∧
    ((31 : ℤ) + 1 - kleinCount 31) ^ 2 ≤ 4 * 3 ^ 2 * 31 := by
  decide +kernel

/-! ## Bolza surface `y² = x⁵ − x` -/




theorem bolzaCount_3_vendored : bolzaCount 3 = 4 := by decide +kernel
theorem bolzaCount_5_vendored : bolzaCount 5 = 6 := by decide +kernel
theorem bolzaCount_7_vendored : bolzaCount 7 = 8 := by decide +kernel
theorem bolzaCount_11_vendored : bolzaCount 11 = 12 := by decide +kernel
theorem bolzaCount_13_vendored : bolzaCount 13 = 14 := by decide +kernel
theorem bolzaCount_17_vendored : bolzaCount 17 = 30 := by decide +kernel
theorem bolzaCount_19_vendored : bolzaCount 19 = 20 := by decide +kernel
theorem bolzaCount_23_vendored : bolzaCount 23 = 24 := by decide +kernel
theorem bolzaCount_29_vendored : bolzaCount 29 = 30 := by decide +kernel
theorem bolzaCount_31_vendored : bolzaCount 31 = 32 := by decide +kernel

/-- Hasse–Weil for Bolza (genus 2): `(p + 1 − N)² ≤ 16 p`, odd primes `p ≤ 31`. -/
theorem bolza_hasse_weil_vendored :
    ((3 : ℤ) + 1 - bolzaCount 3) ^ 2 ≤ 4 * 2 ^ 2 * 3 ∧
    ((5 : ℤ) + 1 - bolzaCount 5) ^ 2 ≤ 4 * 2 ^ 2 * 5 ∧
    ((7 : ℤ) + 1 - bolzaCount 7) ^ 2 ≤ 4 * 2 ^ 2 * 7 ∧
    ((11 : ℤ) + 1 - bolzaCount 11) ^ 2 ≤ 4 * 2 ^ 2 * 11 ∧
    ((13 : ℤ) + 1 - bolzaCount 13) ^ 2 ≤ 4 * 2 ^ 2 * 13 ∧
    ((17 : ℤ) + 1 - bolzaCount 17) ^ 2 ≤ 4 * 2 ^ 2 * 17 ∧
    ((19 : ℤ) + 1 - bolzaCount 19) ^ 2 ≤ 4 * 2 ^ 2 * 19 ∧
    ((23 : ℤ) + 1 - bolzaCount 23) ^ 2 ≤ 4 * 2 ^ 2 * 23 ∧
    ((29 : ℤ) + 1 - bolzaCount 29) ^ 2 ≤ 4 * 2 ^ 2 * 29 ∧
    ((31 : ℤ) + 1 - bolzaCount 31) ^ 2 ≤ 4 * 2 ^ 2 * 31 := by
  decide +kernel

/-! ## Bolza over `𝔽_{p²} = 𝔽_p[i]/(i² − n)` -/










/-- `n` is a quadratic non-residue, so `X² − n` is irreducible and the pairs model `𝔽_{p²}`. -/
theorem nonres_3_vendored : ∀ a : ZMod 3, a * a ≠ 2 := by decide +kernel
theorem nonres_5_vendored : ∀ a : ZMod 5, a * a ≠ 2 := by decide +kernel
theorem nonres_7_vendored : ∀ a : ZMod 7, a * a ≠ 3 := by decide +kernel
theorem nonres_11_vendored : ∀ a : ZMod 11, a * a ≠ 2 := by decide +kernel
theorem nonres_13_vendored : ∀ a : ZMod 13, a * a ≠ 2 := by decide +kernel

theorem bolzaCount2_3_vendored : bolzaCount2 3 2 = 6 := by decide +kernel
theorem bolzaCount2_5_vendored : bolzaCount2 5 2 = 6 := by decide +kernel
theorem bolzaCount2_7_vendored : bolzaCount2 7 3 = 78 := by decide +kernel
theorem bolzaCount2_11_vendored : bolzaCount2 11 2 = 150 := by decide +kernel
theorem bolzaCount2_13_vendored : bolzaCount2 13 2 = 118 := by decide +kernel

/-! ## Genus 2: the zeta numerator from `N₁, N₂`, and the Weil condition in integers

With `s₁ = p + 1 − N₁` and `s₂ = p² + 1 − N₂` (power sums of the inverse roots `αᵢ`), `e₁ = s₁`, `e₂ = (s₁² − s₂)/2`
and `L(T) = 1 − e₁T + e₂T² − p e₁T³ + p²T⁴`.  Writing `βⱼ = αⱼ + p/αⱼ`, the `β` are the roots of
`h(x) = x² − e₁x + (e₂ − 2p)`, and `|αᵢ| = √p` for all `i` iff both roots of `h` are real and in `[−2√p, 2√p]`.
`weil2_ok` is that condition cleared of square roots. -/









instance (p e1 e2 : ℤ) : Decidable (weil2_ok p e1 e2) := by unfold weil2_ok; infer_instance




instance (p N1 N2 : ℤ) : Decidable (parityOk p N1 N2) := by unfold parityOk; infer_instance

theorem bolza_weil2_3_vendored : parityOk 3 (bolzaCount 3) (bolzaCount2 3 2) ∧
    weil2_ok 3 (e1 3 (bolzaCount 3)) (e2 3 (bolzaCount 3) (bolzaCount2 3 2)) := by decide +kernel
theorem bolza_weil2_5_vendored : parityOk 5 (bolzaCount 5) (bolzaCount2 5 2) ∧
    weil2_ok 5 (e1 5 (bolzaCount 5)) (e2 5 (bolzaCount 5) (bolzaCount2 5 2)) := by decide +kernel
theorem bolza_weil2_7_vendored : parityOk 7 (bolzaCount 7) (bolzaCount2 7 3) ∧
    weil2_ok 7 (e1 7 (bolzaCount 7)) (e2 7 (bolzaCount 7) (bolzaCount2 7 3)) := by decide +kernel
theorem bolza_weil2_11_vendored : parityOk 11 (bolzaCount 11) (bolzaCount2 11 2) ∧
    weil2_ok 11 (e1 11 (bolzaCount 11)) (e2 11 (bolzaCount 11) (bolzaCount2 11 2)) := by decide +kernel
theorem bolza_weil2_13_vendored : parityOk 13 (bolzaCount 13) (bolzaCount2 13 2) ∧
    weil2_ok 13 (e1 13 (bolzaCount 13)) (e2 13 (bolzaCount 13) (bolzaCount2 13 2)) := by decide +kernel

end RH.RHCurves
