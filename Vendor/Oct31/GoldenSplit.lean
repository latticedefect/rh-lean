-- VENDORED from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic): the module laid out at Gate A as Plans.Oct31.GoldenSplit, minus the
-- declarations frozen in ['Def_RH_Lattice_GoldenSplit'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Definitions.Def_RH_Lattice_GoldenSplit

-- golden_icosian / GoldenSplit.lean  (2026-10-31).  Scratch for the notes; not built by `lake build`.
-- chi5 is re-declared locally with the same definition as Definitions/Def_RH_Golden_Chi5.lean (so this file is
-- self-contained and does not import the frozen Definitions); the statements are the same shape.
-- Content: chi5 on rational primes = the splitting type of p in Z[phi] = Z[X]/(X^2 - X - 1):
--   chi5 p = 1  <->  X^2 - X - 1 has a root mod p  (exactly two roots: split)
--   chi5 p = -1 <->  no root mod p                  (inert)
--   p = 5: one double root x = 3 (ramified, chi5 5 = 0);  p = 2: no root (inert, chi5 2 = -1).
-- plus: a norm a^2 + a b - b^2 from Z[phi] is never an "inert-type" residue (chi5 <> -1).
-- No so-rry, no na-tive_decide.
import Mathlib

namespace GoldenIcosian







theorem chi5_apply_vendored (a : ZMod 5) : chi5 a = ((quadraticChar (ZMod 5) a : ℤ) : ℂ) := by
  simp [chi5]

theorem chi5_eq_one_iff_vendored (a : ZMod 5) : chi5 a = 1 ↔ quadraticChar (ZMod 5) a = 1 := by
  rw [chi5_apply_vendored]; exact_mod_cast Iff.rfl

theorem chi5_eq_neg_one_iff_vendored (a : ZMod 5) : chi5 a = -1 ↔ quadraticChar (ZMod 5) a = -1 := by
  rw [chi5_apply_vendored]
  constructor
  · intro h
    exact_mod_cast (show (((quadraticChar (ZMod 5) a : ℤ)) : ℂ) = ((-1 : ℤ) : ℂ) by simpa using h)
  · intro h; simp [h]

theorem two_ne_zero_zmod_vendored (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hq ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)

/-- for odd `q`: `X² = X + 1` has a root in `ZMod q` iff `5` is a square (discriminant). -/
theorem root_iff_sq5_vendored (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    (∃ x : ZMod q, x ^ 2 = x + 1) ↔ IsSquare (5 : ZMod q) := by
  have h2 := two_ne_zero_zmod_vendored q hq
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * x - 1, ?_⟩
    linear_combination (-4) * hx
  · rintro ⟨s, hs⟩
    refine ⟨(1 + s) / 2, ?_⟩
    field_simp
    linear_combination (-1 : ZMod q) * hs

/-- **split primes.** For a prime `q ≠ 2, 5`: `χ₅(q) = 1` iff `X² − X − 1` has a root mod `q`
(i.e. `q ≡ ±1 mod 5` iff `q` splits in `ℤ[φ]`; quadratic reciprocity). -/
theorem chi5_nat_eq_one_iff_vendored (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    chi5 (q : ZMod 5) = 1 ↔ ∃ x : ZMod q, x ^ 2 = x + 1 := by
  have h5q : (q : ZMod 5) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hq5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (Fact.out)).1 h).symm
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) hq2
  simp only [Nat.cast_ofNat] at hrec
  rw [root_iff_sq5_vendored q hq2, ← hrec, chi5_eq_one_iff_vendored]
  exact quadraticChar_one_iff_isSquare h5q

/-- **inert primes.** For a prime `q ≠ 2`: `χ₅(q) = −1` iff `X² − X − 1` has no root mod `q`. -/
theorem chi5_nat_eq_neg_one_iff_vendored (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) :
    chi5 (q : ZMod 5) = -1 ↔ ¬ ∃ x : ZMod q, x ^ 2 = x + 1 := by
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := q) (by norm_num) hq2
  simp only [Nat.cast_ofNat] at hrec
  rw [root_iff_sq5_vendored q hq2, ← hrec, chi5_eq_neg_one_iff_vendored]
  exact quadraticChar_neg_one_iff_not_isSquare

/-- a root `x` has exactly the two roots `x`, `1 − x` (sum of roots = 1). -/
theorem roots_of_root_vendored (q : ℕ) [Fact q.Prime] (x y : ZMod q) (hx : x ^ 2 = x + 1) (hy : y ^ 2 = y + 1) :
    y = x ∨ y = 1 - x := by
  have : (y - x) * (y - (1 - x)) = 0 := by linear_combination hy - hx
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- for `q ≠ 5` the two roots are distinct (unramified). -/
theorem roots_distinct_vendored (q : ℕ) [Fact q.Prime] (hq5 : q ≠ 5) (x : ZMod q)
    (hx : x ^ 2 = x + 1) : x ≠ 1 - x := by
  intro h
  have : (2 * x - 1) ^ 2 = 5 := by linear_combination 4 * hx
  have h1 : 2 * x - 1 = 0 := by linear_combination h
  rw [h1] at this
  have h5 : (5 : ZMod q) = 0 := by simpa using this.symm
  have : ((5 : ℕ) : ZMod q) = 0 := by exact_mod_cast h5
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hq5 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_five).1 this)

/-- `p = 2` is inert: no root mod 2, and `χ₅(2) = −1`. -/
theorem not_root_two_vendored : ¬ ∃ x : ZMod 2, x ^ 2 = x + 1 := by decide

theorem chi5_two_vendored : chi5 (2 : ZMod 5) = -1 := by
  rw [chi5_eq_neg_one_iff_vendored, quadraticChar_neg_one_iff_not_isSquare]; decide

/-- `p = 5` is ramified: `X² − X − 1 = (X − 3)²` mod 5 (one double root), `χ₅(5) = 0`. -/
theorem five_double_root_vendored : ∀ x : ZMod 5, x ^ 2 = x + 1 ↔ x = 3 := by decide

theorem five_factor_vendored : ∀ x : ZMod 5, x ^ 2 - x - 1 = (x - 3) ^ 2 := by decide

theorem chi5_five_vendored : chi5 (5 : ZMod 5) = 0 := by
  have : (5 : ZMod 5) = 0 := by decide
  rw [this]
  exact MulChar.map_zero _

/-- the norm form of `ℤ[φ]`, `N(a + bφ) = a² + ab − b²`, never lands on an inert-type residue:
`χ₅(N) ≠ −1`. (`4N = (2a+b)² − 5b²`.) -/
theorem chi5_norm_ne_neg_one_vendored (a b : ℤ) : chi5 ((a ^ 2 + a * b - b ^ 2 : ℤ) : ZMod 5) ≠ -1 := by
  intro h
  rw [chi5_eq_neg_one_iff_vendored, quadraticChar_neg_one_iff_not_isSquare] at h
  apply h
  have key : ∀ a b : ZMod 5,
      a ^ 2 + a * b - b ^ 2 = (3 * (2 * a + b)) * (3 * (2 * a + b)) := by decide
  exact ⟨_, by push_cast; exact key _ _⟩

/-- `N(a + bφ)` from the real golden ratio: `(a + bφ)(a + bψ) = a² + ab − b²`, ψ = conjugate. -/
theorem norm_form_real_vendored (a b : ℝ) :
    (a + b * Real.goldenRatio) * (a + b * Real.goldenConj)
      = a ^ 2 + a * b - b ^ 2 := by
  have h1 : Real.goldenRatio * Real.goldenConj = -1 := Real.goldenRatio_mul_goldenConj
  have h2 : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  linear_combination (a * b) * h2 + b ^ 2 * h1

/-! ### Eichler mass numerics (PARTIAL: only the finite arithmetic is checked here)

`ζ_K(−1) = ζ(−1) · L(−1, χ₅) = (−1/12)(−B_{2,χ₅}/2)` with `B_{2,χ} = 5 Σ_{a=1}^{5} χ(a) B₂(a/5)`.  Mathlib does not
have `L(χ, −1) = −B_{2,χ}/2`; that formula is imported (Washington, Thm 4.2), so below is only the exact evaluation
`B_{2,χ₅} = 4/5` and the rational arithmetic `(1/2)·(1/12)·(B_{2,χ₅}/2) = 1/60 = 1/(120/2)`, i.e. Eichler's mass
`2^{1−2}|ζ_K(−1)|` equals one over the order of `2I / {±1}` (the 120 unit icosians, modulo ±1). -/

theorem chi5_values_vendored : ∀ a : Fin 5, (quadraticChar (ZMod 5) (a.val : ZMod 5) : ℤ) = ![0, 1, -1, -1, 1] a := by
  intro a
  fin_cases a <;> decide

/-- `B_{2,χ₅} = 5 Σ_{a=1}^{5} χ₅(a) B₂(a/5) = 4/5`, `B₂(x) = x² − x + 1/6`. -/
theorem B2chi_vendored : (5 : ℚ) * ∑ a : Fin 5, ((quadraticChar (ZMod 5) (a.val : ZMod 5) : ℤ) : ℚ)
      * (((a.val : ℚ) / 5) ^ 2 - (a.val : ℚ) / 5 + 1 / 6) = 4 / 5 := by
  simp only [chi5_values_vendored, Fin.sum_univ_five]
  simp
  norm_num

theorem mass_numerics_vendored : (1 / 2 : ℚ) * (1 / 12) * ((4 / 5) / 2) = 1 / ((120 : ℚ) / 2) := by norm_num

end GoldenIcosian
