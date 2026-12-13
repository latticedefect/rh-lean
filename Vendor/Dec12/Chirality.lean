-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/Chirality.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Chirality): the module laid out at Gate A as Plans.Dec12.Chirality, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec13.PhaseIndependence
import Definitions.Def_U64_PhaseIndependence

/-!
# The golden chirality

The two chiralities are `φ = (1 + √5)/2` and `ψ = (1 − √5)/2 = −1/φ` (Mathlib's `Real.goldenRatio`, `Real.goldenConj`):
the two roots of `x² − x − 1`, swapped by `√5 ↦ −√5`, on the circle `φ = 2cos(π/5)`, `ψ = 2cos(3π/5)`.
Frobenius chooses the chirality: for a prime `p ∉ {2, 5}`, `5` is a square mod `p` iff `p ≡ ±1 (mod 5)` (quadratic
reciprocity), and in any field of characteristic `p` a root `x` of `x² = x + 1` has `x^p = x` when `p ≡ ±1` and
`x^p = 1 − x` (the other root) when `p ≡ ±2 (mod 5)`.
- `golden_roots`, `golden_swap`: both are roots; their sum is `1`, product `−1`, `ψ = −φ⁻¹`; `φ − ψ = √5`.
- `goldenConj_eq_two_cos`: `ψ = 2cos(3π/5)` (with `RH.PhaseIndependence.goldenRatio_eq_two_cos`, `φ = 2cos(π/5)`,
  imported from `plans_2026-12-13/phase_independence`).
- `five_isSquare_iff`: `IsSquare (5 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4`.
- `frob_golden`: Frobenius fixes the golden root at `p ≡ ±1` and swaps the two roots at `p ≡ ±2 (mod 5)`.
-/

namespace RH.GluedGenus

open Real

/-- **The two chiralities are the two roots of `x² − x − 1`.** On the proof path they are the two golden numbers that
the Frobenius elements choose between. -/
theorem golden_roots_vendored : goldenRatio ^ 2 - goldenRatio - 1 = 0 ∧ goldenConj ^ 2 - goldenConj - 1 = 0 := by
  constructor
  · rw [goldenRatio_sq]; ring
  · rw [goldenConj_sq]; ring

/-- **The swap.** `φ + ψ = 1`, `φψ = −1`, `ψ = −φ⁻¹`, and `φ − ψ = √5`: the two roots differ by the sign of `√5`. -/
theorem golden_swap_vendored : goldenRatio + goldenConj = 1 ∧ goldenRatio * goldenConj = -1 ∧
    goldenConj = -goldenRatio⁻¹ ∧ goldenRatio - goldenConj = √5 := by
  refine ⟨goldenRatio_add_goldenConj, goldenRatio_mul_goldenConj, ?_, goldenRatio_sub_goldenConj⟩
  rw [inv_goldenRatio, neg_neg]

/-- **The other chirality on the circle**: `ψ = 2cos(3π/5)`. With `φ = 2cos(π/5)`
(`RH.PhaseIndependence.goldenRatio_eq_two_cos`) the two chiralities are `2cos` at `π/5` and `3π/5`. -/
theorem goldenConj_eq_two_cos_vendored : goldenConj = 2 * cos (3 * π / 5) := by
  have h3 : 3 * π / 5 = π - 2 * (π / 5) := by ring
  rw [h3, cos_pi_sub, cos_two_mul, cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenConj]
  nlinarith [h5]

/-- `φ = 2cos(π/5)` and `ψ = 2cos(3π/5)` together. -/
theorem golden_two_cos_vendored : goldenRatio = 2 * cos (π / 5) ∧ goldenConj = 2 * cos (3 * π / 5) :=
  ⟨RH.PhaseIndependence.goldenRatio_eq_two_cos_vendored, goldenConj_eq_two_cos_vendored⟩

/-- The squares of `ZMod 5` are `0, 1, 4`. -/
theorem isSquare_zmod_five_vendored (a : ZMod 5) : IsSquare a ↔ a = 0 ∨ a = 1 ∨ a = 4 := by
  unfold IsSquare
  revert a
  decide

/-- For `0 < m < 5`, `m` is a square in `ZMod 5` iff `m = 1` or `m = 4`. -/
theorem isSquare_natCast_zmod_five_vendored (m : ℕ) (hm : m < 5) (h0 : m ≠ 0) :
    IsSquare ((m : ℕ) : ZMod 5) ↔ m = 1 ∨ m = 4 := by
  rw [isSquare_zmod_five_vendored]
  interval_cases m
  · exact absurd rfl h0
  all_goals decide

/-- **Quadratic reciprocity at 5.** For a prime `p ∉ {2, 5}`, `5` is a square mod `p` iff `p ≡ ±1 (mod 5)`. On the proof
path it decides which chirality Frobenius picks at `p`. -/
theorem five_isSquare_iff_vendored (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    IsSquare (5 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  have h5 : ((5 : ℕ) : ZMod p) = (5 : ZMod p) := by norm_num
  rw [h5] at h
  rw [← h]
  have hp0 : p % 5 ≠ 0 := by
    intro h0
    have h5d : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 h5d).symm
  have hc : (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
    rw [ZMod.natCast_mod]
  rw [hc]
  exact isSquare_natCast_zmod_five_vendored _ (Nat.mod_lt _ (by norm_num)) hp0

/-- **Frobenius chooses the chirality.** In a field `K` of characteristic `p ∉ {2, 5}`, a root `x` of `x² = x + 1` has
`x^p = x` when `p ≡ ±1 (mod 5)`, and `x^p = 1 − x` (the other root) when `p ≡ ±2 (mod 5)`. On the proof path it is the
Frobenius at `p` fixing the golden root at the primes split in `ℚ(√5)` and swapping the two chiralities at the inert
ones. -/
theorem frob_golden_vendored {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {x : K} (hx : x ^ 2 = x + 1) :
    ((p % 5 = 1 ∨ p % 5 = 4) → x ^ p = x) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → x ^ p = 1 - x) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff K p 2).1 h'))
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1 ((CharP.cast_eq_zero_iff (ZMod p) p 5).1 h'))
  set r := 2 * x - 1 with hr
  have hr2 : r ^ 2 = 5 := by rw [hr]; linear_combination 4 * hx
  -- Frobenius is additive: `(2x − 1)^p = 2 x^p − 1`
  have htwo : (2 : K) ^ p = 2 := by
    have h := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have hfrob : r ^ p = 2 * x ^ p - 1 := by
    rw [hr, sub_pow_char, mul_pow, one_pow, htwo]
  -- `r^p = r · 5^{(p−1)/2}`
  have hodd : 2 * (p / 2) + 1 = p := Nat.two_mul_div_two_add_one_of_odd (hp.out.odd_of_ne_two hp2)
  have hrp : r ^ p = r * (5 : K) ^ (p / 2) := by
    conv_lhs => rw [← hodd]
    rw [pow_succ, pow_mul, hr2, mul_comm]
  -- Euler's criterion in `ZMod p`, carried into `K`
  have hf5 : ZMod.castHom (dvd_refl p) K ((5 : ZMod p) ^ (p / 2)) = (5 : K) ^ (p / 2) := by
    rw [map_pow, map_ofNat]
  have heul := ZMod.euler_criterion p h5ne
  have hpm := ZMod.pow_div_two_eq_neg_one_or_one p h5ne
  constructor
  · intro hsp
    have h1 : (5 : ZMod p) ^ (p / 2) = 1 := heul.1 ((five_isSquare_iff_vendored p hp2 hp5).2 hsp)
    have h5K : (5 : K) ^ (p / 2) = 1 := by rw [← hf5, h1, map_one]
    have e : 2 * x ^ p - 1 = 2 * x - 1 := by rw [← hfrob, hrp, h5K, mul_one]
    have e2 : 2 * (x ^ p - x) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left h2)
  · intro hsp
    have hnsq : ¬ IsSquare (5 : ZMod p) := by
      rw [five_isSquare_iff_vendored p hp2 hp5]
      omega
    have h1 : (5 : ZMod p) ^ (p / 2) = -1 := hpm.resolve_left fun h => hnsq (heul.2 h)
    have h5K : (5 : K) ^ (p / 2) = -1 := by rw [← hf5, h1, map_neg, map_one]
    have e : 2 * x ^ p - 1 = -(2 * x - 1) := by rw [← hfrob, hrp, h5K, mul_neg_one]
    have e2 : 2 * (x ^ p - (1 - x)) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left h2)

end RH.GluedGenus

#print axioms RH.GluedGenus.golden_roots_vendored
#print axioms RH.GluedGenus.golden_swap_vendored
#print axioms RH.GluedGenus.goldenConj_eq_two_cos_vendored
#print axioms RH.GluedGenus.golden_two_cos_vendored
#print axioms RH.GluedGenus.isSquare_zmod_five_vendored
#print axioms RH.GluedGenus.isSquare_natCast_zmod_five_vendored
#print axioms RH.GluedGenus.five_isSquare_iff_vendored
#print axioms RH.GluedGenus.frob_golden_vendored
