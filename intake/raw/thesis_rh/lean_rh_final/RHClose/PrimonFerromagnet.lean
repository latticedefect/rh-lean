/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.LeeYangDoor
import RiemannHypothesis.PrimonGasLeeYang

/-!
# RHClose.PrimonFerromagnet — every ferromagnet on the primes is Lee–Yang on `Re s = ½`

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on:**
- `RHClose/LeeYangDoor.lean`: `isingZ_ne_zero_of_norm_gt_one` (the `‖z i‖ > 1` half of Lee–Yang).
- `ClassicalRH/LeeYang/NSpinFull.lean`: `isingZ`, `ruelle_core` (the `‖z i‖ < 1` half).
- `RiemannHypothesis/PrimonGasLeeYang.lean` (S19): `factor_zero_re`, `finite_gas_zero_re` — the
  `J = 0` gas `∏ (1 + p^{-s})` has its zeros on `Re s = 0`; here the same gas in the normalized
  fugacity `p^{½-s}` has them on `Re s = ½`, and so does EVERY ferromagnetic coupling.
- Mathlib: `Complex.norm_cpow_eq_rpow_re_of_pos`, `Real.rpow_lt_one_of_one_lt_of_neg`,
  `Real.one_lt_rpow_of_pos_of_lt_one_of_neg` (verify names), `Finset.prod_one_add`.

## The statement (ledger 2026-09-03rr §C1)

Sites `i : Fin n` carry bases `p i > 1` (the primes, or any reals `> 1`); the normalized fugacity
is `ẑ_i = p_i^{½ - s}`. Then `‖ẑ_i‖ = p_i^{½ - Re s}` is `< 1` for every `i` when `Re s > ½` and
`> 1` for every `i` when `Re s < ½`: all fugacities cross the unit circle together, on the
critical line. Lee–Yang (both halves) gives: for `β > 0` and any symmetric `J ≥ 0`, the partition
function `primonZ n J β p s = isingZ n J β ẑ` vanishes only on `Re s = ½`. With `J = 0` this is
S19 shifted by one half: `primonZ n 0 β p s = ∏ i, (1 + p_i^{½ - s})`.
-/

namespace RHClose.PrimonFerromagnet

open Complex ClassicalRH.LeeYang.NSpinFull RHClose.LeeYangDoor

noncomputable section

/-- The normalized prime fugacities `ẑ_i = p_i^{½ - s}`. -/
def primeFugacity {n : ℕ} (p : Fin n → ℝ) (s : ℂ) : Fin n → ℂ :=
  fun i => (p i : ℂ) ^ ((1 / 2 : ℂ) - s)

/-- The prime-fugacity ferromagnet. -/
def primonZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (p : Fin n → ℝ) (s : ℂ) : ℂ :=
  isingZ n J β (primeFugacity p s)

/-- `‖p^{½-s}‖ = p^{½ - Re s}` for `p > 0` (`Complex.norm_cpow_eq_rpow_re_of_pos`). -/
theorem norm_primeFugacity {n : ℕ} (p : Fin n → ℝ) (s : ℂ) (i : Fin n) (hp : 0 < p i) :
    ‖primeFugacity p s i‖ = (p i) ^ (1 / 2 - s.re) := by
  unfold primeFugacity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
  congr 1
  simp [Complex.sub_re]

/-- `Re s > ½` puts every fugacity inside the unit disc: `ruelle_core`. -/
theorem primonZ_ne_zero_of_half_lt_re (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ) (hs : 1 / 2 < s.re) :
    primonZ n J β p s ≠ 0 := by
  unfold primonZ
  apply ruelle_core n J β hβ hJnn hJsymm
  intro i
  rw [norm_primeFugacity p s i (lt_trans zero_lt_one (hp i))]
  exact Real.rpow_lt_one_of_one_lt_of_neg (hp i) (by linarith)

/-- `Re s < ½` puts every fugacity outside the unit disc: `isingZ_ne_zero_of_norm_gt_one`. -/
theorem primonZ_ne_zero_of_re_lt_half (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ) (hs : s.re < 1 / 2) :
    primonZ n J β p s ≠ 0 := by
  unfold primonZ
  apply isingZ_ne_zero_of_norm_gt_one n J β hβ hJnn hJsymm
  intro i
  rw [norm_primeFugacity p s i (lt_trans zero_lt_one (hp i))]
  exact Real.one_lt_rpow (hp i) (by linarith)

/-- **Every ferromagnet on the primes is Lee–Yang on the critical line:** a zero of `primonZ`
has `Re s = ½`. -/
theorem primonZ_zero_re (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ) (h : primonZ n J β p s = 0) :
    s.re = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact primonZ_ne_zero_of_re_lt_half n J β hβ hJnn hJsymm p hp s hlt h
  · exact primonZ_ne_zero_of_half_lt_re n J β hβ hJnn hJsymm p hp s hgt h

/-- With `J = 0` the ferromagnet is the free gas `∏ (1 + p_i^{½-s})` (S19 in the normalized
fugacity): `isingZ` with zero coupling is `Σ_S ∏_{i∈S} z_i`, i.e. `Finset.prod_one_add`. -/
theorem primonZ_zero_coupling (n : ℕ) (β : ℝ) (p : Fin n → ℝ) (s : ℂ) :
    primonZ n (fun _ _ => 0) β p s = ∏ i, (1 + (p i : ℂ) ^ ((1 / 2 : ℂ) - s)) := by
  unfold primonZ isingZ primeFugacity
  simp only [Finset.sum_const_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  rw [Finset.prod_one_add, Finset.powerset_univ]

/-- S19's finite gas, restated: the zeros of `∏ (1 + p_i^{½-s})` lie on `Re s = ½`
(from `primonZ_zero_re` with `J = 0`, or directly from `PrimonGasLeeYang.finite_gas_zero_re`
shifted by `½`). -/
theorem free_gas_zero_re_half (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 1 < p i) (s : ℂ)
    (h : ∏ i, (1 + (p i : ℂ) ^ ((1 / 2 : ℂ) - s)) = 0) : s.re = 1 / 2 := by
  apply primonZ_zero_re n (fun _ _ => 0) 1 zero_lt_one (fun _ _ => le_refl 0) (fun _ _ => rfl) p hp s
  rw [primonZ_zero_coupling]
  exact h

end

end RHClose.PrimonFerromagnet
