-- MOVED from intake/raw/plans_2026-11-21/closed_polynomial/ExponentDeficit.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentLadder
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentLevels

/-!
# ExponentDeficit: in exponents the Hecke deficit is the point count minus Weil's lower bound

Tom, 2026-11-21: "would it be the lower bound if in proper exponent form".

For an eigenvalue `a + b` of `T_p` (`ab = p`) the Hecke deficit at rung `x` is `4 p^x − (a^x + b^x)²`: the room under the
bound `|a^x + b^x| ≤ 2 p^{x/2}`. In exponents it is the rung `2x`:

* `deficit_eq`: `4 (ab)^x − (a^x + b^x)² = 2 (ab)^x − (a^{2x} + b^{2x})`.
* `sum_deficit_eq`, `sum_deficit_eq_points`: summed over `g` pairs with `ab = P`, and with a count
  `N = P^{2x} + 1 − Σ (a^{2x} + b^{2x})`, the deficits add to `N − (P^{2x} + 1 − 2 g P^x)`: the points over the field with
  `P^{2x}` elements minus Weil's lower bound for genus `g`.
* On a certificate with `n` curves (genus `n − 1`), prime 2, rung 1: `deficitTrace_eq_points`, the trace of `8 − B₂²`
  off the photon is `#X₀(q)(𝔽₄) − (5 − 4(n − 1))`; `weil_lower_iff_deficit`.
* Level 167, by the kernel: deficit `71 = 20 − (−51)`.

On the proof path: the deficit of a level, read in exponents, is a point count against Weil's bound; one level over a
growing field.
-/

set_option autoImplicit false

namespace RH.ExponentDeficit

open RH.FillM8 RH.LevelJoin.HeckeTwo RH.ExponentLadder RH.ExponentLevels

section pair

variable {R : Type*} [CommRing R]

/-- **The deficit in exponents.** The room of the rung-`x` power sum under its bound is the rung `2x`:
`4 (ab)^x − (a^x + b^x)² = 2 (ab)^x − (a^{2x} + b^{2x})`. -/
theorem deficit_eq (a b : R) (x : ℕ) :
    4 * (a * b) ^ x - pw a b x ^ 2 = 2 * (a * b) ^ x - pw a b (2 * x) := by
  rw [pw_double]
  ring

/-- The deficits of a finite family of pairs with `ab = P`, summed: `2 g P^x` minus the rung-`2x` power sums. -/
theorem sum_deficit_eq {ι : Type*} (s : Finset ι) (a b : ι → R) (P : R) (x : ℕ) (h : ∀ i ∈ s, a i * b i = P) :
    ∑ i ∈ s, (4 * P ^ x - pw (a i) (b i) x ^ 2) = 2 * (s.card : R) * P ^ x - ∑ i ∈ s, pw (a i) (b i) (2 * x) := by
  have h1 : ∀ i ∈ s, 4 * P ^ x - pw (a i) (b i) x ^ 2 = 2 * P ^ x - pw (a i) (b i) (2 * x) := by
    intro i hi
    rw [← h i hi]
    exact deficit_eq (a i) (b i) x
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The summed deficit is the point count minus Weil's lower bound.** With `N = P^{2x} + 1 − Σ (a^{2x} + b^{2x})` (the
points over the field with `P^{2x}` elements), the deficits of the `g` pairs add to `N − (P^{2x} + 1 − 2 g P^x)`. -/
theorem sum_deficit_eq_points {ι : Type*} (s : Finset ι) (a b : ι → R) (P : R) (x : ℕ) (h : ∀ i ∈ s, a i * b i = P)
    (N : R) (hN : N = P ^ (2 * x) + 1 - ∑ i ∈ s, pw (a i) (b i) (2 * x)) :
    ∑ i ∈ s, (4 * P ^ x - pw (a i) (b i) x ^ 2) = N - (P ^ (2 * x) + 1 - 2 * (s.card : R) * P ^ x) := by
  rw [sum_deficit_eq s a b P x h, hN]
  ring

end pair

/-! ## On a certificate: prime 2, rung 1 -/

/-- The Hecke-2 deficit of a level summed over its curves off the photon: the trace of `8 − B₂²` minus the photon's
`8 − 9`. -/
def deficitTrace {n : ℕ} (c : BrandtCert n) : ℤ := 8 * ((n : ℤ) - 1) - (trBSq c - 9)

/-- Weil's lower bound for the points over `𝔽₄` of a curve of genus `g`: `4 + 1 − 2 g √4`. -/
def weilLowerF4 (g : ℤ) : ℤ := 4 + 1 - 2 * g * 2

/-- **The level's deficit is its points over `𝔽₄` minus Weil's lower bound** (genus `n − 1` for `n` curves). -/
theorem deficitTrace_eq_points {n : ℕ} (c : BrandtCert n) :
    deficitTrace c = pointsF4 c - weilLowerF4 ((n : ℤ) - 1) := by
  unfold deficitTrace pointsF4 weilLowerF4
  ring

/-- Weil's lower bound for the level's curve over `𝔽₄` holds exactly when the level's summed deficit is nonnegative. -/
theorem weil_lower_iff_deficit {n : ℕ} (c : BrandtCert n) :
    weilLowerF4 ((n : ℤ) - 1) ≤ pointsF4 c ↔ 0 ≤ deficitTrace c := by
  rw [deficitTrace_eq_points]
  constructor <;> intro h <;> linarith

/-- Level 167 (15 curves, genus 14): the deficit is 71, the points over `𝔽₄` are 20, Weil's lower bound is `−51`. -/
theorem deficit_167 : deficitTrace c167 = 71 ∧ pointsF4 c167 = 20 ∧ weilLowerF4 (15 - 1) = -51 := by decide +kernel

end RH.ExponentDeficit
