import Mathlib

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

namespace RH.Plans.RHCurves

open Finset

/-! ## Klein quartic -/

/-- The Klein quartic form. -/
def kleinF {p : ℕ} (x y z : ZMod p) : ZMod p := x ^ 3 * y + y ^ 3 * z + z ^ 3 * x

/-- Projective `𝔽_p`-points of `x³y + y³z + z³x = 0`, one per point, via `[1:y:z]`, `[0:1:z]`, `[0:0:1]`. -/
def kleinCount (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p)).filter (fun v => kleinF (1 : ZMod p) v.1 v.2 = 0)).card
  + ((univ : Finset (ZMod p)).filter (fun z => kleinF (0 : ZMod p) 1 z = 0)).card
  + (if kleinF (0 : ZMod p) 0 1 = 0 then 1 else 0)

/-- Nonzero solutions of the cone `kleinF = 0` in `𝔽_p³`. -/
def kleinCone (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p × ZMod p)).filter
    (fun v => v ≠ 0 ∧ kleinF v.1 v.2.1 v.2.2 = 0)).card

theorem kleinCount_2 : kleinCount 2 = 3 := by decide +kernel
theorem kleinCount_3 : kleinCount 3 = 4 := by decide +kernel
theorem kleinCount_5 : kleinCount 5 = 6 := by decide +kernel
theorem kleinCount_11 : kleinCount 11 = 12 := by decide +kernel
theorem kleinCount_13 : kleinCount 13 = 14 := by decide +kernel
theorem kleinCount_17 : kleinCount 17 = 18 := by decide +kernel
theorem kleinCount_19 : kleinCount 19 = 20 := by decide +kernel
theorem kleinCount_23 : kleinCount 23 = 24 := by decide +kernel
theorem kleinCount_29 : kleinCount 29 = 24 := by decide +kernel
theorem kleinCount_31 : kleinCount 31 = 32 := by decide +kernel
/-- Bad prime, for the record (singular fibre, not a genus-3 count). -/
theorem kleinCount_7 : kleinCount 7 = 8 := by decide +kernel

/-- The normalisation check: cone count `= (p - 1) ·` projective count (good primes ≤ 13). -/
theorem kleinCone_eq_2 : kleinCone 2 = (2 - 1) * kleinCount 2 := by decide +kernel
theorem kleinCone_eq_3 : kleinCone 3 = (3 - 1) * kleinCount 3 := by decide +kernel
theorem kleinCone_eq_5 : kleinCone 5 = (5 - 1) * kleinCount 5 := by decide +kernel
theorem kleinCone_eq_11 : kleinCone 11 = (11 - 1) * kleinCount 11 := by decide +kernel
theorem kleinCone_eq_13 : kleinCone 13 = (13 - 1) * kleinCount 13 := by decide +kernel

/-- Hasse–Weil for the Klein quartic (genus 3): `(p + 1 − N)² ≤ 36 p`, good primes `p ≤ 31`. -/
theorem klein_hasse_weil_counts :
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

/-- Affine points of `y² = x⁵ − x` over `𝔽_p`, plus the single point at infinity. -/
def bolzaCount (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p)).filter (fun v => v.2 ^ 2 = v.1 ^ 5 - v.1)).card + 1

theorem bolzaCount_3 : bolzaCount 3 = 4 := by decide +kernel
theorem bolzaCount_5 : bolzaCount 5 = 6 := by decide +kernel
theorem bolzaCount_7 : bolzaCount 7 = 8 := by decide +kernel
theorem bolzaCount_11 : bolzaCount 11 = 12 := by decide +kernel
theorem bolzaCount_13 : bolzaCount 13 = 14 := by decide +kernel
theorem bolzaCount_17 : bolzaCount 17 = 30 := by decide +kernel
theorem bolzaCount_19 : bolzaCount 19 = 20 := by decide +kernel
theorem bolzaCount_23 : bolzaCount 23 = 24 := by decide +kernel
theorem bolzaCount_29 : bolzaCount 29 = 30 := by decide +kernel
theorem bolzaCount_31 : bolzaCount 31 = 32 := by decide +kernel

/-- Hasse–Weil for Bolza (genus 2): `(p + 1 − N)² ≤ 16 p`, odd primes `p ≤ 31`. -/
theorem bolza_hasse_weil :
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

/-- Multiplication in `𝔽_p[i]/(i² − n)`, elements as pairs `(a, b) = a + b i`. -/
def mul2 {p : ℕ} (n : ZMod p) (u v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u.1 * v.1 + n * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

/-- `x⁵ − x` in `𝔽_p[i]/(i² − n)`. -/
def quintic2 {p : ℕ} (n : ZMod p) (x : ZMod p × ZMod p) : ZMod p × ZMod p :=
  let x2 := mul2 n x x
  let x4 := mul2 n x2 x2
  let x5 := mul2 n x4 x
  (x5.1 - x.1, x5.2 - x.2)

/-- Affine points of `y² = x⁵ − x` over `𝔽_{p²}`, plus infinity. -/
def bolzaCount2 (p : ℕ) [NeZero p] (n : ZMod p) : ℕ :=
  ((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
    (fun v => mul2 n v.2 v.2 = quintic2 n v.1)).card + 1

/-- `n` is a quadratic non-residue, so `X² − n` is irreducible and the pairs model `𝔽_{p²}`. -/
theorem nonres_3 : ∀ a : ZMod 3, a * a ≠ 2 := by decide +kernel
theorem nonres_5 : ∀ a : ZMod 5, a * a ≠ 2 := by decide +kernel
theorem nonres_7 : ∀ a : ZMod 7, a * a ≠ 3 := by decide +kernel
theorem nonres_11 : ∀ a : ZMod 11, a * a ≠ 2 := by decide +kernel
theorem nonres_13 : ∀ a : ZMod 13, a * a ≠ 2 := by decide +kernel

theorem bolzaCount2_3 : bolzaCount2 3 2 = 6 := by decide +kernel
theorem bolzaCount2_5 : bolzaCount2 5 2 = 6 := by decide +kernel
theorem bolzaCount2_7 : bolzaCount2 7 3 = 78 := by decide +kernel
theorem bolzaCount2_11 : bolzaCount2 11 2 = 150 := by decide +kernel
theorem bolzaCount2_13 : bolzaCount2 13 2 = 118 := by decide +kernel

/-! ## Genus 2: the zeta numerator from `N₁, N₂`, and the Weil condition in integers

With `s₁ = p + 1 − N₁` and `s₂ = p² + 1 − N₂` (power sums of the inverse roots `αᵢ`), `e₁ = s₁`, `e₂ = (s₁² − s₂)/2`
and `L(T) = 1 − e₁T + e₂T² − p e₁T³ + p²T⁴`.  Writing `βⱼ = αⱼ + p/αⱼ`, the `β` are the roots of
`h(x) = x² − e₁x + (e₂ − 2p)`, and `|αᵢ| = √p` for all `i` iff both roots of `h` are real and in `[−2√p, 2√p]`.
`weil2_ok` is that condition cleared of square roots. -/

def e1 (p N1 : ℤ) : ℤ := p + 1 - N1
def e2 (p N1 N2 : ℤ) : ℤ := ((p + 1 - N1) ^ 2 - (p ^ 2 + 1 - N2)) / 2

/-- Real roots of `h` in `[−2√p, 2√p]`, cleared of square roots. -/
def weil2_ok (p e1 e2 : ℤ) : Prop :=
  4 * (e2 - 2 * p) ≤ e1 ^ 2 ∧ e1 ^ 2 ≤ 16 * p ∧ 0 ≤ 2 * p + e2 ∧ 4 * p * e1 ^ 2 ≤ (2 * p + e2) ^ 2

instance (p e1 e2 : ℤ) : Decidable (weil2_ok p e1 e2) := by unfold weil2_ok; infer_instance

/-- Divisibility: `s₁² − s₂` is even, so `e₂` is an integer. -/
def parityOk (p N1 N2 : ℤ) : Prop := 2 ∣ ((p + 1 - N1) ^ 2 - (p ^ 2 + 1 - N2))

instance (p N1 N2 : ℤ) : Decidable (parityOk p N1 N2) := by unfold parityOk; infer_instance

theorem bolza_weil2_3 : parityOk 3 (bolzaCount 3) (bolzaCount2 3 2) ∧
    weil2_ok 3 (e1 3 (bolzaCount 3)) (e2 3 (bolzaCount 3) (bolzaCount2 3 2)) := by decide +kernel
theorem bolza_weil2_5 : parityOk 5 (bolzaCount 5) (bolzaCount2 5 2) ∧
    weil2_ok 5 (e1 5 (bolzaCount 5)) (e2 5 (bolzaCount 5) (bolzaCount2 5 2)) := by decide +kernel
theorem bolza_weil2_7 : parityOk 7 (bolzaCount 7) (bolzaCount2 7 3) ∧
    weil2_ok 7 (e1 7 (bolzaCount 7)) (e2 7 (bolzaCount 7) (bolzaCount2 7 3)) := by decide +kernel
theorem bolza_weil2_11 : parityOk 11 (bolzaCount 11) (bolzaCount2 11 2) ∧
    weil2_ok 11 (e1 11 (bolzaCount 11)) (e2 11 (bolzaCount 11) (bolzaCount2 11 2)) := by decide +kernel
theorem bolza_weil2_13 : parityOk 13 (bolzaCount 13) (bolzaCount2 13 2) ∧
    weil2_ok 13 (e1 13 (bolzaCount 13)) (e2 13 (bolzaCount 13) (bolzaCount2 13 2)) := by decide +kernel

end RH.Plans.RHCurves
