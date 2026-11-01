-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/ConcreteRamanujan167.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.ConcreteRamanujan167, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concrete Ramanujan bound for the Brandt module B₂(167)

This file proves, **ax-iom-free**, that every root of the rational factorization
of the characteristic polynomial of the Hecke operator `T₂ = B₂(167)` — apart
from the Eisenstein eigenvalue `λ₀ = 3` — obeys the Ramanujan–Petersson bound
`|λ| ≤ 2√2 = 2√q` (`q = 2`), as stated in §2.4 of
*Classical RH from Wick Rotation and Ricci Flow on Supersingular Isogeny Graphs*.

Over `ℚ` the characteristic polynomial factors as
`(T − 3) · (T² + T − 1) · Q₁₂(T)`, with the explicit
`Q₁₂(T) = T¹² − 2T¹¹ − 17T¹⁰ + 33T⁹ + 103T⁸ − 189T⁷ − 277T⁶`
`         + 447T⁵ + 363T⁴ − 433T³ − 205T² + 120T + 9`
extracted from `BrandtModule(167).hecke_matrix(2)` in SageMath.

* The orbit-a factor `T² + T − 1` has roots `{1/φ, −φ} ⊂ ℚ(√5)`.
* The orbit-b factor `Q₁₂` has 12 real roots, all in `(−2√2, 2√2)`
  (numerically `r_min ≈ −2.549`, `r_max ≈ 2.639`).

The main theorem `ramanujan_bound_167` shows the union of these roots lies in
`[−2√2, 2√2]`.

## Proof strategy

`|x| ≤ 2√2 ⇔ x² ≤ 8`, so it suffices to bound `x² ≤ 8` for every root.

* **Orbit-a (golden pair).** From `x² + x − 1 = 0`, `nlinarith` yields `x² ≤ 8`
  (the witness `(x+7)² ≥ 0` rules out the spurious far-negative branch).

* **Orbit-b (Q₁₂).** A generic Cauchy/Lagrange coefficient bound only gives
  `|x| ≤ 1 + max|aᵢ| = 448`, far weaker than `2√2`. Instead we use an explicit
  positivity certificate at the rational threshold `a = 11/4` (note
  `r_max ≈ 2.639 < 11/4 = 2.75 < 2√2 ≈ 2.828`): the Taylor expansion of `Q₁₂`
  about `a` (resp. `−a`) has **all positive** coefficients, because `a` exceeds
  every real root of `Q₁₂` and of all its derivatives. Cleared of denominators
  (multiplying by `4¹² = 16777216`) this becomes the integer identity
  `16777216 · Q₁₂(x) = Σₖ Bₖ (4x − 11)ᵏ` with every `Bₖ > 0`, giving
  `Q₁₂(x) > 0` for `x ≥ 11/4`, and symmetrically `Σₖ Dₖ (−4x − 11)ᵏ` for
  `x ≤ −11/4`. Hence any root satisfies `|x| < 11/4 < 2√2`.

All coefficients were computed and the identities verified exactly (in `ℚ`)
before transcription; `ring` re-checks each identity inside Lean.
-/

namespace RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167

/-- The degree-12 orbit-b factor `Q₁₂(T)` of the characteristic polynomial of
the Brandt/Hecke matrix `B₂(167)`, extracted from
`BrandtModule(167).hecke_matrix(2)`. -/
def Q12 (x : ℝ) : ℝ :=
  x^12 - 2*x^11 - 17*x^10 + 33*x^9 + 103*x^8 - 189*x^7 - 277*x^6
    + 447*x^5 + 363*x^4 - 433*x^3 - 205*x^2 + 120*x + 9

/-- `x² ≤ 8` is exactly the Ramanujan bound `|x| ≤ 2√2 = 2√q` at `q = 2`. -/
lemma abs_le_two_sqrt_two {x : ℝ} (h : x^2 ≤ 8) : |x| ≤ 2 * Real.sqrt 2 := by
  have h8 : (2 : ℝ) * Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8:ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h8, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- Orbit-b positivity, right tail: `Q₁₂(x) > 0` for `x ≥ 11/4` (`> r_max`).
The scaled integer identity `16777216 · Q₁₂(x) = Σₖ Bₖ (4x − 11)ᵏ` has all
`Bₖ > 0`; with `4x − 11 ≥ 0` every term is nonnegative and `B₀ > 0`. -/
lemma Q12_pos_right {x : ℝ} (hx : 11/4 ≤ x) : 0 < Q12 x := by
  have hu : (0:ℝ) ≤ 4 * x - 11 := by linarith
  have key : (16777216 : ℝ) * Q12 x =
      8069784361
      + 33829526188*(4 * x - 11)
      + 47281826618*(4 * x - 11)^2
      + 32249184076*(4 * x - 11)^3
      + 12702757375*(4 * x - 11)^4
      + 3149246872*(4 * x - 11)^5
      + 514811916*(4 * x - 11)^6
      + 56783032*(4 * x - 11)^7
      + 4244791*(4 * x - 11)^8
      + 211772*(4 * x - 11)^9
      + 6746*(4 * x - 11)^10
      + 124*(4 * x - 11)^11
      + 1*(4 * x - 11)^12 := by
    unfold Q12; ring
  have hpos : (0:ℝ) < 16777216 * Q12 x := by
    rw [key]
    linarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
      pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8, pow_nonneg hu 9, pow_nonneg hu 10,
      pow_nonneg hu 11, pow_nonneg hu 12]
  linarith

/-- Orbit-b positivity, left tail: `Q₁₂(x) > 0` for `x ≤ −11/4` (`< r_min`).
The scaled integer identity `16777216 · Q₁₂(x) = Σₖ Dₖ (−4x − 11)ᵏ` has all
`Dₖ > 0`; with `−4x − 11 ≥ 0` every term is nonnegative and `D₀ > 0`. -/
lemma Q12_pos_left {x : ℝ} (hx : x ≤ -11/4) : 0 < Q12 x := by
  have hu : (0:ℝ) ≤ -4 * x - 11 := by linarith
  have key : (16777216 : ℝ) * Q12 x =
      88148323033
      + 258945778524*(-4 * x - 11)
      + 280619651338*(-4 * x - 11)^2
      + 150431471004*(-4 * x - 11)^3
      + 47105960671*(-4 * x - 11)^4
      + 9421236856*(-4 * x - 11)^5
      + 1262845356*(-4 * x - 11)^6
      + 116074840*(-4 * x - 11)^7
      + 7340455*(-4 * x - 11)^8
      + 314028*(-4 * x - 11)^9
      + 8682*(-4 * x - 11)^10
      + 140*(-4 * x - 11)^11
      + 1*(-4 * x - 11)^12 := by
    unfold Q12; ring
  have hpos : (0:ℝ) < 16777216 * Q12 x := by
    rw [key]
    linarith [hu, pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4, pow_nonneg hu 5,
      pow_nonneg hu 6, pow_nonneg hu 7, pow_nonneg hu 8, pow_nonneg hu 9, pow_nonneg hu 10,
      pow_nonneg hu 11, pow_nonneg hu 12]
  linarith

/-- **Concrete Ramanujan bound at `p = 167`.**
Every root of the cuspidal factor `(T² + T − 1) · Q₁₂(T)` of the characteristic
polynomial of `B₂(167)` satisfies `|λ| ≤ 2√2 = 2√q` (the Deligne/Ramanujan–
Petersson bound at `q = 2`). Proved ax-iom-free: `#print axioms` shows only
`[propext, Classical.choice, Quot.sound]`. -/
theorem ramanujan_bound_167 (x : ℝ)
    (h : (x^2 + x - 1) * Q12 x = 0) : |x| ≤ 2 * Real.sqrt 2 := by
  have hx2 : x^2 ≤ 8 := by
    rcases mul_eq_zero.mp h with hg | hq
    · -- orbit-a: golden pair, roots {1/φ, −φ}, both with x² ≤ 8
      nlinarith [hg, sq_nonneg (x + 7)]
    · -- orbit-b: contradiction via the two tail-positivity lemmas
      by_contra hcon
      have hcon' : 8 < x^2 := not_le.mp hcon
      rcases le_total x 0 with hx0 | hx0
      · have hle : x ≤ -11/4 := by nlinarith [hcon', hx0]
        linarith [Q12_pos_left hle, hq]
      · have hge : 11/4 ≤ x := by nlinarith [hcon', hx0]
        linarith [Q12_pos_right hge, hq]
  exact abs_le_two_sqrt_two hx2

end RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167
