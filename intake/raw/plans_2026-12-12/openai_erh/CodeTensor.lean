import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The code chain as a tensor in OpenAI's price geometry

The single hole is the character table of `ℤ/2`, the `2 × 2` tensor `hole (a, x) = (−1)^{a x}`. Its `n`-th tensor power,
read bit by bit on the cube `Fin n → Fin 2`, is the code tensor `code (a, x) = (−1)^{a·x}`. Its rows and their negatives
are the words of the first-order Reed–Muller code `RM(1, n)`, the extended Hamming code at `n = 3`.

In OpenAI's prices (`FlexPrice`, ported unchanged), with bit `i` at site `σ i`:
- `code_eq_tpow`: the code is their `tpow` of the hole.
- `code_pure`: the code is a pure tensor of their geometry, one hole per bit, each local at its site.
- `walsh_walsh`: the code transform applied twice is multiplication by `2^n`.
- `price_walsh_le`: the code transform never raises a price. This is their `mono_kernel`, the code's entries being units.
- `price_le_walsh`: it lowers a price by at most `log v(2^n)`.
- `price_walsh_eq_of_v_two`: at a place with `v 2 = 1`, every odd place, the code transform keeps every price.
- `price_walsh_two_adic`: at a place with `v 2 = 1/2`, the `2`-adic place, it lowers a price by at most `n log 2`, one
  `log 2` per bit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

/-- The cube `Fin n → Fin 2`: the coordinates of the code tensor. -/
abbrev Cube (n : ℕ) := Fin n → Fin 2

/-- The single hole: the character table of `ℤ/2`, `hole (a, x) = (−1)^{a x}`. -/
def hole (K : Type) [Field K] : Fin 2 × Fin 2 → K := fun p => (-1) ^ (p.1.val * p.2.val)

/-- The code tensor on the cube: `code (a, x) = (−1)^{a·x}`. -/
def code (K : Type) [Field K] (n : ℕ) : Cube n × Cube n → K :=
  fun p => (-1) ^ (∑ i, (p.1 i).val * (p.2 i).val)

/-- The code tensor is the `n`-th tensor power of the hole, read bit by bit. -/
theorem code_eq_tpow (K : Type) [Field K] (n : ℕ) (a x : Cube n) :
    code K n (a, x) = tpow (hole K) n (fun i => (a i, x i)) := by
  rw [tpow_apply]
  simp only [code, hole]
  rw [Finset.prod_pow_eq_pow_sum]

/-- The cube layout: bit `i` at the site `σ i`. -/
def cubeLayout {S : Type} {n : ℕ} (σ : Fin n → S) : Layout S (Cube n) :=
  Layout.pi (fun i => Layout.atom (σ i) (Fin 2))

/-- The code tensor is pure on the doubled cube layout: a product of factors, the factor at each site depending only on the
bits placed there. -/
theorem code_pure (K : Type) [Field K] {S : Type} {n : ℕ} (σ : Fin n → S) :
    ((cubeLayout σ).prod (cubeLayout σ)).Pure (code K n) := by
  classical
  refine ⟨Finset.univ.image σ, 1,
    fun t p => ∏ i ∈ Finset.univ.filter (fun i => σ i = t), hole K (p.1 i, p.2 i), ?_, ?_⟩
  · intro t p q hpq
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : σ i = t := (Finset.mem_filter.1 hi).2
    simp only [cubeLayout, Layout.rel_prod, Layout.rel_pi, Layout.rel_atom] at hpq
    rw [hpq.1 i hi'.symm, hpq.2 i hi'.symm]
  · intro p
    rw [one_mul, Finset.prod_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem σ (Finset.mem_univ i))]
    simp only [code, hole]
    rw [Finset.prod_pow_eq_pow_sum]

/-- The code transform: `walsh T y = Σ_x T x · code (x, y)`. -/
def walsh (K : Type) [Field K] {n : ℕ} (T : Cube n → K) : Cube n → K :=
  fun y => ∑ x, T x * code K n (x, y)

/-- The hole times itself, summed over the middle bit: `2` on the diagonal, `0` off it. -/
theorem sum_hole_mul (K : Type) [Field K] (s t : Fin 2) :
    ∑ u : Fin 2, hole K (s, u) * hole K (u, t) = if s = t then 2 else 0 := by
  fin_cases s <;> fin_cases t <;> simp [hole, Fin.sum_univ_two]
  norm_num

/-- The code times itself, summed over the middle point of the cube: `2^n` on the diagonal, `0` off it. -/
theorem sum_code_mul (K : Type) [Field K] (n : ℕ) (x z : Cube n) :
    ∑ y, code K n (x, y) * code K n (y, z) = if x = z then (2 : K) ^ n else 0 := by
  have h : ∀ y : Cube n, code K n (x, y) * code K n (y, z) = ∏ i, (hole K (x i, y i) * hole K (y i, z i)) := by
    intro y
    rw [code_eq_tpow, code_eq_tpow, tpow_apply, tpow_apply, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i u => hole K (x i, u) * hole K (u, z i))]
  simp_rw [sum_hole_mul]
  split_ifs with hxz
  · subst hxz
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The code transform applied twice is multiplication by `2^n`. -/
theorem walsh_walsh (K : Type) [Field K] {n : ℕ} (T : Cube n → K) :
    walsh K (walsh K T) = (2 ^ n : K) • T := by
  funext z
  simp only [walsh, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_code_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The code transform never raises a price, at any place. -/
theorem price_walsh_le {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (P : FlexPrice S v) {n : ℕ} (σ : Fin n → S)
    (T : Cube n → K) :
    P.val (cubeLayout σ) (walsh K T) ≤ P.val (cubeLayout σ) T := by
  refine P.mono_kernel (f := code K n) (code_pure K σ) (fun i => ?_) (fun y => rfl)
  simp only [code]
  rw [map_pow, AbsoluteValue.map_neg, map_one, one_pow]

/-- The code transform lowers a price by at most `log v(2^n)`. -/
theorem price_le_walsh {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (P : FlexPrice S v) {n : ℕ} (σ : Fin n → S)
    (T : Cube n → K) :
    logBot (v (2 ^ n)) + P.val (cubeLayout σ) T ≤ P.val (cubeLayout σ) (walsh K T) := by
  have h := price_walsh_le P σ (walsh K T)
  rw [walsh_walsh, P.val_smul] at h
  exact h

/-- At a place with `v 2 = 1` the code transform keeps every price. -/
theorem price_walsh_eq_of_v_two {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (P : FlexPrice S v) {n : ℕ}
    (σ : Fin n → S) (T : Cube n → K) (h2 : v 2 = 1) :
    P.val (cubeLayout σ) (walsh K T) = P.val (cubeLayout σ) T := by
  refine le_antisymm (price_walsh_le P σ T) ?_
  have h := price_le_walsh P σ T
  rwa [map_pow, h2, one_pow, logBot, if_neg one_ne_zero, Real.log_one, WithBot.coe_zero, zero_add] at h

/-- At a place with `v 2 = 1/2` the code transform lowers a price by at most `n log 2`. -/
theorem price_walsh_two_adic {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (P : FlexPrice S v) {n : ℕ}
    (σ : Fin n → S) (T : Cube n → K) (h2 : v 2 = 1 / 2) :
    ((-(n * Real.log 2) : ℝ) : WithBot ℝ) + P.val (cubeLayout σ) T ≤ P.val (cubeLayout σ) (walsh K T) ∧
      P.val (cubeLayout σ) (walsh K T) ≤ P.val (cubeLayout σ) T := by
  refine ⟨?_, price_walsh_le P σ T⟩
  have h := price_le_walsh P σ T
  have hl : logBot (v (2 ^ n)) = ((-(n * Real.log 2) : ℝ) : WithBot ℝ) := by
    rw [map_pow, h2, logBot, if_neg (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).ne']
    congr 1
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  rwa [hl] at h

end RH.OpenAIERH.Tensor
