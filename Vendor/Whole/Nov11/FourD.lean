-- VENDORED from intake/raw/plans_2026-11-11/e8_4d/FourD.lean@a5a114f9 (whole file, sealed as it is; source sha256 098ba2e34974e2c79ce33997dc19880cd949ab9e7c9fe0718e139b3bca739af8): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov02.DLadderFour
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The four-dimensional side: Hurwitz shells, the photon, and the isotropy of nearest-neighbour stars

Two facts set against the four-dimensional hypercubic lattice of OpenAI's Yang–Mills submission (`ℤ⁴`, symmetry the
signed permutations of the axes).

* **The photon on the Hurwitz lattice** (`hurwitz_shell_odd`, `hurwitz_shell_prime`). For odd `n`, the Hurwitz
  quaternions of norm `n` (the shell of radius `√n` of the four-dimensional Hurwitz lattice, which contains `ℤ⁴`)
  number `24 · σ₁(n)`, `24` being the number of norm-one elements; this is the photon law `T n · photon = σ₁(n) · photon`
  of `RH.BrandtTower.photon_eigen` for the one-class order. From the sealed Jacobi count
  `RH.DLadder.Four.card_S_eq_vendored`.
* **Isotropy of the nearest-neighbour stars.** For a finite star `S ⊂ ℚ⁴` the moment
  `m_k(S, x) = Σ_{v ∈ S} ⟨v, x⟩^k`; the star is isotropic at degree `k` when `m_k(S, x)` is a multiple of `|x|^k`.
  The hypercubic star `±eᵢ` (8 vectors) is isotropic at degree 2 and not at degree 4 (`cubic_moment_two`,
  `cubic_not_isotropic_four`); the star of the 24 vectors `±eᵢ`, `(±½, ±½, ±½, ±½)` is isotropic at degrees 2 and 4 and
  not at degree 6 (`hurwitz_moment_two`, `hurwitz_moment_four`, `hurwitz_not_isotropic_six`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.FourD

open RH.DLadder.Four

/-! ## The Hurwitz shells -/

/-- For odd `n ≥ 1` the odd-divisor sum is `σ₁(n)`. -/
theorem Fo_eq_sigma_of_odd {n : ℕ} (hn : Odd n) : Fo n = ArithmeticFunction.sigma 1 n := by
  rw [Fo, ArithmeticFunction.sigma_one_apply]
  congr 1
  exact Finset.filter_true_of_mem fun d hd => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)

/-- **The photon on the Hurwitz lattice.** For odd `n ≥ 1`, `#{Hurwitz quaternions of norm n} = 24 · σ₁(n)`, with
`24 = #{norm one}`. Proof path: the photon eigenvalue `σ₁(n)` of the Brandt module as a count of four-dimensional
lattice vectors. -/
theorem hurwitz_shell_odd {n : ℕ} (hn0 : 0 < n) (hn : Odd n) :
    (S n).card = (S 1).card * ArithmeticFunction.sigma 1 n := by
  rw [card_S_eq_vendored n hn0, card_S_one, Fo_eq_sigma_of_odd hn]

/-- For an odd prime `ℓ`, the norm-`ℓ` shell is `24 (ℓ + 1)`: the `ℓ + 1` Hecke neighbours, each with its 24 units.
Proof path: the Brandt matrix of the one-class order at `ℓ` is `ℓ + 1`, the photon. -/
theorem hurwitz_shell_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) :
    (S ℓ).card = (S 1).card * (ℓ + 1) := by
  rw [hurwitz_shell_odd hℓ.pos (hℓ.odd_of_ne_two h2), ArithmeticFunction.sigma_one_apply,
    Nat.Prime.sum_divisors hℓ]

/-! ## Moments of nearest-neighbour stars -/

/-- `⟨v, x⟩` on `ℚ⁴`. -/
def dot4 (v x : ℚ × ℚ × ℚ × ℚ) : ℚ := v.1 * x.1 + v.2.1 * x.2.1 + v.2.2.1 * x.2.2.1 + v.2.2.2 * x.2.2.2

/-- `|x|²` on `ℚ⁴`. -/
def nsq4 (x : ℚ × ℚ × ℚ × ℚ) : ℚ := dot4 x x

/-- The moment `m_k(S, x) = Σ_{v ∈ S} ⟨v, x⟩^k`. -/
def moment (S : List (ℚ × ℚ × ℚ × ℚ)) (k : ℕ) (x : ℚ × ℚ × ℚ × ℚ) : ℚ := (S.map fun v => dot4 v x ^ k).sum

/-- The hypercubic star: the eight vectors `±eᵢ`. -/
def cubicStar : List (ℚ × ℚ × ℚ × ℚ) :=
  [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0),
   (0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, -1)]

/-- The 24 vectors `±eᵢ` and `(±½, ±½, ±½, ±½)`. -/
def hurwitzStar : List (ℚ × ℚ × ℚ × ℚ) :=
  cubicStar ++
  [(1/2, 1/2, 1/2, 1/2), (1/2, 1/2, 1/2, -1/2), (1/2, 1/2, -1/2, 1/2), (1/2, 1/2, -1/2, -1/2),
   (1/2, -1/2, 1/2, 1/2), (1/2, -1/2, 1/2, -1/2), (1/2, -1/2, -1/2, 1/2), (1/2, -1/2, -1/2, -1/2),
   (-1/2, 1/2, 1/2, 1/2), (-1/2, 1/2, 1/2, -1/2), (-1/2, 1/2, -1/2, 1/2), (-1/2, 1/2, -1/2, -1/2),
   (-1/2, -1/2, 1/2, 1/2), (-1/2, -1/2, 1/2, -1/2), (-1/2, -1/2, -1/2, 1/2), (-1/2, -1/2, -1/2, -1/2)]

theorem cubicStar_length : cubicStar.length = 8 := rfl
theorem hurwitzStar_length : hurwitzStar.length = 24 := rfl

/-- Every vector of the 24-vector star has `|v|² = 1`. -/
theorem hurwitzStar_unit : ∀ v ∈ hurwitzStar, nsq4 v = 1 := by
  simp only [hurwitzStar, cubicStar, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, nsq4, dot4]
  norm_num

/-- The hypercubic star is isotropic at degree 2: `m₂ = 2 |x|²`. -/
theorem cubic_moment_two (x : ℚ × ℚ × ℚ × ℚ) : moment cubicStar 2 x = 2 * nsq4 x := by
  simp only [moment, cubicStar, nsq4, dot4, List.map, List.sum_cons, List.sum_nil]
  ring

/-- The hypercubic star at degree 4: `m₄ = 2 Σ xᵢ⁴`. -/
theorem cubic_moment_four (x : ℚ × ℚ × ℚ × ℚ) :
    moment cubicStar 4 x = 2 * (x.1 ^ 4 + x.2.1 ^ 4 + x.2.2.1 ^ 4 + x.2.2.2 ^ 4) := by
  simp only [moment, cubicStar, dot4, List.map, List.sum_cons, List.sum_nil]
  ring

/-- **The hypercubic star is not isotropic at degree 4.** Proof path: the leading rotation-breaking structure of
the `ℤ⁴` lattice. -/
theorem cubic_not_isotropic_four : ¬ ∃ c : ℚ, ∀ x, moment cubicStar 4 x = c * nsq4 x ^ 2 := by
  rintro ⟨c, hc⟩
  have h1 := hc (1, 0, 0, 0)
  have h2 := hc (1, 1, 0, 0)
  rw [cubic_moment_four] at h1 h2
  simp only [nsq4, dot4] at h1 h2
  norm_num at h1 h2
  linarith

/-- The 24-vector star at degree 2: `m₂ = 6 |x|²`. -/
theorem hurwitz_moment_two (x : ℚ × ℚ × ℚ × ℚ) : moment hurwitzStar 2 x = 6 * nsq4 x := by
  simp only [moment, hurwitzStar, cubicStar, nsq4, dot4, List.cons_append, List.nil_append, List.map,
    List.sum_cons, List.sum_nil]
  ring

/-- **The 24-vector star is isotropic at degree 4:** `m₄ = 3 |x|⁴`. Proof path: no degree-4 rotation breaking in the
four-dimensional Hurwitz lattice's star. -/
theorem hurwitz_moment_four (x : ℚ × ℚ × ℚ × ℚ) : moment hurwitzStar 4 x = 3 * nsq4 x ^ 2 := by
  simp only [moment, hurwitzStar, cubicStar, nsq4, dot4, List.cons_append, List.nil_append, List.map,
    List.sum_cons, List.sum_nil]
  ring

/-- **The 24-vector star is not isotropic at degree 6.** Proof path: its first rotation-breaking degree. -/
theorem hurwitz_not_isotropic_six : ¬ ∃ c : ℚ, ∀ x, moment hurwitzStar 6 x = c * nsq4 x ^ 3 := by
  rintro ⟨c, hc⟩
  have h1 := hc (1, 0, 0, 0)
  have h2 := hc (1, 1, 0, 0)
  simp only [moment, hurwitzStar, cubicStar, nsq4, dot4, List.cons_append, List.nil_append, List.map,
    List.sum_cons, List.sum_nil] at h1 h2
  norm_num at h1 h2
  linarith

/-- The odd moments of both stars vanish (each star is symmetric under `v ↦ −v`). -/
theorem moments_odd_zero (x : ℚ × ℚ × ℚ × ℚ) :
    moment cubicStar 3 x = 0 ∧ moment hurwitzStar 3 x = 0 ∧ moment hurwitzStar 5 x = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [moment, hurwitzStar, cubicStar, dot4, List.cons_append, List.nil_append, List.map,
      List.sum_cons, List.sum_nil]
    ring

end RH.FourD

#print axioms RH.FourD.Fo_eq_sigma_of_odd
#print axioms RH.FourD.hurwitz_shell_odd
#print axioms RH.FourD.hurwitz_shell_prime
#print axioms RH.FourD.hurwitzStar_unit
#print axioms RH.FourD.cubic_moment_two
#print axioms RH.FourD.cubic_not_isotropic_four
#print axioms RH.FourD.hurwitz_moment_two
#print axioms RH.FourD.hurwitz_moment_four
#print axioms RH.FourD.hurwitz_not_isotropic_six
#print axioms RH.FourD.moments_odd_zero
