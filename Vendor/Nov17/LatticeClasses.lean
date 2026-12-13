-- VENDORED from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses): the module laid out at Gate A as Plans.Nov17.LatticeClasses, minus the
-- declarations frozen in ['Def_U64_LatticeClasses'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov17.WalkEntropy
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_WalkEntropy

/-!
# The half-step between lattice classes (2026-11-16)

Tom: "so what does it unlock fo rus here"; "Yes, build it"; then, for the norm 3 at level 167, "why at 167?" and
"Yes, norm 3".

`YMGap/HalfBlock.lean` and `YMGap/E8Block.lean` have the half-step of a block on `ℤ⁴` and on `E₈`. Those lattices
have one class: every half-step sublattice has the shape of the lattice itself, and the average over the
half-steps of a given norm is a number. The thesis's gap is a statement about the families with several classes,
where a half-step moves from one class to another. This file states that case.

## The family

`HalfStepFamily ι`: classes `ι` (the shapes of the lattices), a norm `q`, a table `count i j` (how many of the
`q + 1` half-step sublattices of a lattice of class `i` have class `j`) and masses. Two fields: `ward` (every row
sums to `q + 1`) and `balance` (the table is symmetric for the masses: Eichler). For the classes of a quaternion
order of level `p` the table is the Brandt matrix `B_q(p)`.

* `HalfStepFamily.walk`: the walk of the family, a `Walk` of `YMGap/WalkEntropy.lean`: from a lattice to one of its
  `q + 1` half-step sublattices. On an observable of the class, a step is the average over the half-steps.
* `HalfStepFamily.Ramanujan`: the bound of Ramanujan and Deligne, `Σ mᵢ (Σⱼ count i j · uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the
  observables with weighted sum zero. A hypothesis for a general family.

## What the bound gives

For any reversible walk whose step contracts the square norm by `κ` off the constants (`Walk.Contracts κ`):

* **`Walk.sqLoss_step_le`**: for every observable, the loss of the square norm in one step is at most `κ` times
  the loss of the step before, at every step. Nothing is subtracted from the observable: the constants drop out
  (`sqLoss_add_const`, Ward), and the perfect square `y² ≤ xz` does the rest (`ip_sq_le`, `gap_form_of_sq`). This
  is the statement `WordLossContraction` (`YMGap/LossContraction.lean`) asks of the mixed theory, for a walk.
* **`Walk.poincare`**, **`Walk.dissipation_ge`**: with `κ = r²`, the loss `½ Σ c_ij (uᵢ − uⱼ)²` is at least
  `(1 − r)` times the variance, and the entropy `−Σ πᵢ log fᵢ` is dissipated at least at `(1 − r)` times the
  variance of `log f`.

For a family with the bound (`HalfStepFamily.contracts`): `κ = 4q/(q + 1)²`, `r = 2√q/(q + 1)`, and
`1 − r = (√q − 1)²/(q + 1)` (`one_sub_r`): the thesis's gap `(√q − 1)²` over the number of half-steps.

## The families

* `oneClass q`: one class (`ℤ⁴`, `E₈`). The bound is empty (`oneClass_ramanujan`).
* `level11_two`, `level11_three`: level 11, two classes, `B₂(11) = (1 2; 3 0)`, `B₃(11) = (2 2; 3 1)`, masses
  `3 : 2`. The bound is proved (`level11_two_ramanujan`, `level11_three_ramanujan`: off the constants the tables
  act by `−2` and by `−1`), so the loss contracts by `8/9` and by `3/4` (`level11_two_sqLoss`,
  `level11_three_sqLoss`).
* `level167_two`: level 167, the fifteen classes, `brandt167 = B₂(167)`, `mass167`. Ward and Eichler by the
  kernel (`brandt167_ward`, `brandt167_balance`). **The bound is proved** (`level167_two_ramanujan`) from an exact
  certificate: integers `N > 0`, `a_k ≥ 0` and integer vectors `v_k` with `N · G = Σ a_k v_k v_kᵀ` for
  `G = 83 (8 M − Bᵀ M B) + m mᵀ` (`cert167_entry`, by the kernel), so `N · 83 · (8 Σ m u² − Σ m (Bu)²)` is a sum of
  squares when `Σ m u = 0`. Hence **`level167_two_sqLoss`** (the loss contracts by `8/9` at every half-step) and
  **`level167_two_dissipation`** (the entropy is dissipated at the rate `(√2 − 1)²/3`), with no hypothesis.
* `level167_three`: level 167, the same fifteen classes, the half-steps of norm 3, `brandt167_three = B₃(167)`.
  In the thesis the norm 3 is the strong sector. **The bound is proved** (`level167_three_ramanujan`) from its own
  certificate (`cert167_three_entry`), so **`level167_three_sqLoss`** (the loss contracts by `3/4` at every
  half-step) and **`level167_three_dissipation`** (the rate `(√3 − 1)²/4`), with no hypothesis.
* **`HalfStepFamily.ramanujan_of_certificate`**: the step from a certificate to the bound, for any family on
  `Fin n` with integer masses. Both proofs at 167 are instances; another level or norm needs only its table and
  its certificate.

Nothing depends on 167. It is the level the thesis calls the vacuum level, and the level whose tables are here.

The tables and the certificate come from Sage: `BrandtModule(11)`, `BrandtModule(167)` (`hecke_matrix`,
`monodromy_weights`), and `scripts/cert167.sage` (the rational `LDLᵀ` elimination of `G`; `sage scripts/cert167.sage`
for the norm 2, with the argument `3` for the norm 3). Sage's largest eigenvalue off the constants is `2.6393` in
absolute value for `B₂(167)`, against `2√2 = 2.8284`, and `3.3646` for `B₃(167)`, against `2√3 = 3.4641`. rh-lean has the
bound at 167 as a sealed statement (`ramanujan167_form_nonneg`, used by
`intake/raw/plans_2026-11-15/hecke_walk/HeckeWalk.lean`); the proof here is a separate one, at this project's pin.

## What is not here

* **The lattices.** `count` is a table. That the tables are the Brandt matrices of the quaternion orders of
  levels 11 and 167 is Sage's computation, not a Lean statement. No quaternion order of level `p`, no ideal class
  and no half-step map between lattices of different classes is constructed (`HalfBlock.lean` and `E8Block.lean`
  have the maps for one class).
* **Deligne's theorem.** `Ramanujan` is a hypothesis for a general family. It is proved for the four tables here
  by computation.
* **A gauge field.** The observables see the class of the lattice only. The average over the half-steps of an
  observable of a gauge field on these lattices is not defined, and nothing here bears on `WordLossContraction`
  for the Yang–Mills construction. `level167_two_sqLoss` is that statement's shape for a walk on fifteen states.
* The norms beyond 2 and 3 at 167, and other levels.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open Finset

/-! ### A reversible walk that contracts off the constants -/

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)










lemma ip_self_nonneg_vendored (u : ι → ℝ) : 0 ≤ w.ip u u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.π_pos i).le (mul_self_nonneg _)

lemma total_pos_vendored [Nonempty ι] : 0 < w.total :=
  Finset.sum_pos (fun i _ => w.π_pos i) Finset.univ_nonempty

/-- **The step is self-adjoint for the weights** (detailed balance). -/
theorem ip_step_left_vendored (u v : ι → ℝ) : w.ip (w.step u) v = w.ip u (w.step v) := by
  have h1 : w.ip (w.step u) v = ∑ i, ∑ j, w.c i j * (u j * v i) := by
    unfold ip step
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  have h2 : w.ip u (w.step v) = ∑ i, ∑ j, w.c i j * (u i * v j) := by
    unfold ip step
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [w.c_symm_vendored j i]

/-- **Ward: the step commutes with adding a constant.** -/
lemma step_add_const_vendored (u : ι → ℝ) (a : ℝ) (i : ι) :
    w.step (fun j => u j + a) i = w.step u i + a := by
  unfold step
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, w.ward i, one_mul]

/-- The weights are stationary: the weighted sum is kept by the step. -/
lemma wsum_step_vendored (u : ι → ℝ) : w.wsum (w.step u) = w.wsum u := by
  unfold wsum step
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← w.sum_c_col_vendored j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring

lemma wsum_add_const_vendored (u : ι → ℝ) (a : ℝ) : w.wsum (fun i => u i + a) = w.wsum u + a * w.total := by
  unfold wsum total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ip_add_const_vendored (u : ι → ℝ) (a : ℝ) :
    w.ip (fun i => u i + a) (fun i => u i + a) = w.ip u u + 2 * a * w.wsum u + a ^ 2 * w.total := by
  unfold ip wsum total
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Cauchy–Schwarz inequality of the pairing. -/
theorem ip_sq_le_vendored (u v : ι → ℝ) : w.ip u v ^ 2 ≤ w.ip u u * w.ip v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w.π i) * u i)
    (fun i => Real.sqrt (w.π i) * v i)
  have hs : ∀ i, Real.sqrt (w.π i) * Real.sqrt (w.π i) = w.π i := fun i =>
    Real.mul_self_sqrt (w.π_pos i).le
  have e1 : ∑ i, Real.sqrt (w.π i) * u i * (Real.sqrt (w.π i) * v i) = w.ip u v :=
    Finset.sum_congr rfl fun i _ => by
      calc Real.sqrt (w.π i) * u i * (Real.sqrt (w.π i) * v i)
          = (Real.sqrt (w.π i) * Real.sqrt (w.π i)) * (u i * v i) := by ring
        _ = w.π i * (u i * v i) := by rw [hs i]
  have e2 : ∀ x : ι → ℝ, ∑ i, (Real.sqrt (w.π i) * x i) ^ 2 = w.ip x x := fun x =>
    Finset.sum_congr rfl fun i _ => by
      calc (Real.sqrt (w.π i) * x i) ^ 2
          = (Real.sqrt (w.π i) * Real.sqrt (w.π i)) * (x i * x i) := by ring
        _ = w.π i * (x i * x i) := by rw [hs i]
  rw [e1, e2 u, e2 v] at h
  exact h







/-- **Ward: the constants drop out of the loss.** -/
theorem sqLoss_add_const_vendored (u : ι → ℝ) (a : ℝ) : w.sqLoss (fun i => u i + a) = w.sqLoss u := by
  have e : w.step (fun i => u i + a) = fun i => w.step u i + a := funext (w.step_add_const_vendored u a)
  unfold sqLoss
  rw [e, w.ip_add_const_vendored, w.ip_add_const_vendored, w.wsum_step_vendored]
  ring

/-- With `x`, `y`, `z` the square norms of `v`, `Pv`, `P²v`: contraction `y ≤ κx` and the perfect square
`y² ≤ xz` give `y − z ≤ κ (x − y)`. -/
lemma gap_form_of_sq_vendored {κ x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hκ1 : κ ≤ 1)
    (h1 : y ≤ κ * x) (hcs : y ^ 2 ≤ x * z) : y - z ≤ κ * (x - y) := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · have hy0 : y = 0 := le_antisymm (by rw [← hx0] at h1; simpa using h1) hy
    rw [← hx0, hy0]
    simpa using hz
  · have hyx : y ≤ x := h1.trans (by nlinarith)
    have key : 0 ≤ x * (κ * (x - y) - (y - z)) := by
      have e : x * (κ * (x - y) - (y - z)) = (κ * x - y) * (x - y) + (x * z - y ^ 2) := by ring
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 := (mul_nonneg_iff_of_pos_left hxpos).mp key
    linarith

/-- **The loss contracts at every step, for every observable.** If one step contracts the square norm by `κ ≤ 1`
off the constants, the loss of each step is at most `κ` times the loss of the step before. Nothing is subtracted
from the observable: the constants drop out. This is the statement `WordLossContraction` asks of the mixed
theory, for a walk. -/
theorem sqLoss_step_le_vendored [Nonempty ι] {κ : ℝ} (hκ1 : κ ≤ 1) (hc : w.Contracts κ) (u : ι → ℝ) :
    w.sqLoss (w.step u) ≤ κ * w.sqLoss u := by
  have hT := w.total_pos_vendored
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(w.wsum u) / w.total := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => u i + a := ⟨_, rfl⟩
  have hvs : w.wsum v = 0 := by
    rw [hv, w.wsum_add_const_vendored, ha, div_mul_cancel₀ _ hT.ne']
    ring
  have e1 : w.sqLoss u = w.sqLoss v := by rw [hv, w.sqLoss_add_const_vendored]
  have e2 : w.sqLoss (w.step u) = w.sqLoss (w.step v) := by
    have e : w.step v = fun i => w.step u i + a := by
      rw [hv]
      exact funext (w.step_add_const_vendored u a)
    rw [e, w.sqLoss_add_const_vendored]
  rw [e1, e2]
  have h1 := hc v hvs
  have hcs : w.ip (w.step v) (w.step v) ^ 2
      ≤ w.ip v v * w.ip (w.step (w.step v)) (w.step (w.step v)) := by
    have h := w.ip_sq_le_vendored v (w.step (w.step v))
    rwa [← w.ip_step_left_vendored v (w.step v)] at h
  exact gap_form_of_sq_vendored (w.ip_self_nonneg_vendored v) (w.ip_self_nonneg_vendored _) (w.ip_self_nonneg_vendored _) hκ1 h1 hcs

/-- After `k` steps the loss is at most `κ^k` times the first loss. -/
theorem sqLoss_iterate_le_vendored [Nonempty ι] {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hc : w.Contracts κ)
    (u : ι → ℝ) (k : ℕ) : w.sqLoss (w.step^[k] u) ≤ κ ^ k * w.sqLoss u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc w.sqLoss (w.step (w.step^[k] u)) ≤ κ * w.sqLoss (w.step^[k] u) :=
          w.sqLoss_step_le_vendored hκ1 hc _
      _ ≤ κ * (κ ^ k * w.sqLoss u) := mul_le_mul_of_nonneg_left ih hκ0
      _ = κ ^ k * κ * w.sqLoss u := by ring




lemma loss_add_const_vendored (u : ι → ℝ) (a : ℝ) : w.loss (fun i => u i + a) = w.loss u := by
  unfold loss
  simp only [add_sub_add_right_eq_sub]

/-- **A gap gives a Poincaré inequality.** If one step contracts the square norm by `r²` off the constants, the
loss `½ Σ c_ij (u_i − u_j)²` is at least `(1 − r)` times the variance. -/
theorem poincare_vendored [Nonempty ι] {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (u : ι → ℝ) :
    (1 - r) * w.var u ≤ w.loss u := by
  have hT := w.total_pos_vendored
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(w.wsum u) / w.total := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => u i + a := ⟨_, rfl⟩
  have hvs : w.wsum v = 0 := by
    rw [hv, w.wsum_add_const_vendored, ha, div_mul_cancel₀ _ hT.ne']
    ring
  have hvar : w.var u = w.ip v v := by
    show w.ip u u - w.wsum u ^ 2 / w.total = w.ip v v
    rw [hv, w.ip_add_const_vendored, ha]
    field_simp
    ring
  have hloss : w.loss u = w.loss v := by rw [hv, w.loss_add_const_vendored]
  have hle : w.loss v = w.ip v v - w.ip v (w.step v) := by
    rw [w.loss_eq_vendored]
    unfold ip
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := hc v hvs
  have hcs := w.ip_sq_le_vendored v (w.step v)
  have h2 : w.ip v (w.step v) ≤ r * w.ip v v := by
    have hsq : w.ip v (w.step v) ^ 2 ≤ (r * w.ip v v) ^ 2 := by
      calc w.ip v (w.step v) ^ 2 ≤ w.ip v v * w.ip (w.step v) (w.step v) := hcs
        _ ≤ w.ip v v * (r ^ 2 * w.ip v v) := mul_le_mul_of_nonneg_left h1 (w.ip_self_nonneg_vendored v)
        _ = (r * w.ip v v) ^ 2 := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg hr0 (w.ip_self_nonneg_vendored v)))
  rw [hvar, hloss, hle]
  have e : (1 - r) * w.ip v v = w.ip v v - r * w.ip v v := by ring
  rw [e]
  linarith

/-- **A gap gives a rate to the entropy.** The entropy `R(f) = −Σ π_i log f_i` is dissipated at least at
`(1 − r)` times the variance of `log f`. -/
theorem dissipation_ge_vendored [Nonempty ι] {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : (1 - r) * w.var (fun i => Real.log (f i)) ≤ w.dissipation f :=
  (w.poincare_vendored hr0 hc _).trans (w.loss_log_le_dissipation_vendored f hf)

end Walk

/-! ### A family of lattice classes with half-steps between them -/




namespace HalfStepFamily

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)













theorem kappa_nonneg_vendored : 0 ≤ F.kappa := by
  unfold kappa
  positivity

theorem kappa_le_one_vendored : F.kappa ≤ 1 := by
  unfold kappa
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((F.q : ℝ) - 1)]

theorem r_nonneg_vendored : 0 ≤ F.r := by
  unfold r
  positivity

theorem r_sq_vendored : F.r ^ 2 = F.kappa := by
  unfold r kappa
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

/-- **The gap of the averaged half-step is the thesis's `(√q − 1)²`, over `q + 1`.** -/
theorem one_sub_r_vendored : 1 - F.r = (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) := by
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have h : Real.sqrt F.q ^ 2 = (F.q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  unfold r
  rw [eq_div_iff hq.ne', sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']
  linear_combination (-1 : ℝ) * h

/-- **With the bound, one averaged half-step contracts the square norm by `4q/(q + 1)²` off the constants.** -/
theorem contracts_vendored (h : F.Ramanujan) : F.walk.Contracts F.kappa := by
  intro u hu
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have hstep : ∀ i, F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := fun i => by
    show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR := h u hu
  show ∑ i, F.mass i * (F.walk.step u i * F.walk.step u i)
    ≤ F.kappa * ∑ i, F.mass i * (u i * u i)
  have e1 : ∑ i, F.mass i * (F.walk.step u i * F.walk.step u i)
      = (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hstep i, ← pow_two, div_pow, mul_div_assoc]
  have e2 : ∑ i, F.mass i * (u i * u i) = ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, kappa, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact hR

/-- **In the class sector the loss contracts at every step.** For every observable of the class, the loss of one
averaged half-step is at most `4q/(q + 1)²` times the loss of the one before. -/
theorem sqLoss_step_le_vendored [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) :
    F.walk.sqLoss (F.walk.step u) ≤ F.kappa * F.walk.sqLoss u :=
  F.walk.sqLoss_step_le_vendored F.kappa_le_one_vendored (F.contracts_vendored h) u

theorem sqLoss_iterate_le_vendored [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) (k : ℕ) :
    F.walk.sqLoss (F.walk.step^[k] u) ≤ F.kappa ^ k * F.walk.sqLoss u :=
  F.walk.sqLoss_iterate_le_vendored F.kappa_nonneg_vendored F.kappa_le_one_vendored (F.contracts_vendored h) u k

/-- **The Poincaré inequality of the family**, with the constant `(√q − 1)²/(q + 1)`. -/
theorem poincare_vendored [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var u ≤ F.walk.loss u := by
  rw [← F.one_sub_r_vendored]
  exact F.walk.poincare_vendored F.r_nonneg_vendored (by rw [F.r_sq_vendored]; exact F.contracts_vendored h) u

/-- **The entropy of the family is dissipated at the rate of the gap.** -/
theorem dissipation_ge_vendored [Nonempty ι] (h : F.Ramanujan) (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var (fun i => Real.log (f i))
      ≤ F.walk.dissipation f := by
  rw [← F.one_sub_r_vendored]
  exact F.walk.dissipation_ge_vendored F.r_nonneg_vendored (by rw [F.r_sq_vendored]; exact F.contracts_vendored h) f hf

end HalfStepFamily

/-! ### The families -/




/-- With one class the bound is empty: an observable of the class with weighted sum zero is zero. -/
theorem oneClass_ramanujan_vendored (q : ℕ) : (oneClass q).Ramanujan := by
  intro u hu
  have h0 : u () = 0 := by simpa [oneClass] using hu
  simp [oneClass, h0]




/-- **The bound holds at level 11 for the half-steps of norm 2.** Off the constants the sum over the half-steps is
multiplication by `−2` (the coefficient `a₂` of the elliptic curve of conductor `11`), and `4 ≤ 8`. -/
theorem level11_two_ramanujan_vendored : level11_two.Ramanujan := by
  intro u hu
  have h0 : 3 * u 0 + 2 * u 1 = 0 := by simpa [level11_two, Fin.sum_univ_two] using hu
  have h1 : u 1 = -(3 / 2) * u 0 := by linarith
  simp only [level11_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  rw [h1]
  nlinarith [sq_nonneg (u 0)]




/-- **The bound holds at level 11 for the half-steps of norm 3**: off the constants the sum is multiplication by
`−1`, and `1 ≤ 12`. -/
theorem level11_three_ramanujan_vendored : level11_three.Ramanujan := by
  intro u hu
  have h0 : 3 * u 0 + 2 * u 1 = 0 := by simpa [level11_three, Fin.sum_univ_two] using hu
  have h1 : u 1 = -(3 / 2) * u 0 := by linarith
  simp only [level11_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_ofNat, Nat.cast_one]
  rw [h1]
  nlinarith [sq_nonneg (u 0)]

/-- **At level 11 the loss of a class observable contracts by `8/9` at every half-step of norm 2.** No hypothesis. -/
theorem level11_two_sqLoss_vendored (u : Fin 2 → ℝ) :
    level11_two.walk.sqLoss (level11_two.walk.step u) ≤ 8 / 9 * level11_two.walk.sqLoss u := by
  have h := level11_two.sqLoss_step_le_vendored level11_two_ramanujan_vendored u
  have e : level11_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level11_two]
    norm_num
  rwa [e] at h

/-- **and by `3/4` at every half-step of norm 3.** -/
theorem level11_three_sqLoss_vendored (u : Fin 2 → ℝ) :
    level11_three.walk.sqLoss (level11_three.walk.step u) ≤ 3 / 4 * level11_three.walk.sqLoss u := by
  have h := level11_three.sqLoss_step_le_vendored level11_three_ramanujan_vendored u
  have e : level11_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level11_three]
    norm_num
  rwa [e] at h



















/-! ### The bound at level 167, by an exact certificate -/

section certificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A weighted sum of squares of linear forms, as a quadratic form. -/
lemma sum_sq_linear_vendored (c : κ → ℝ) (W : κ → ι → ℝ) (u : ι → ℝ) :
    ∑ k, c k * (∑ i, W k i * u i) ^ 2 = ∑ i, ∑ j, (∑ k, c k * W k i * W k j) * (u i * u j) := by
  have h : ∀ k, c k * (∑ i, W k i * u i) ^ 2
      = ∑ i, ∑ j, c k * W k i * W k j * (u i * u j) := fun k => by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

/-- A weighted sum of squares of the coordinates, as a quadratic form. -/
lemma sum_sq_diag_vendored [DecidableEq ι] (m : ι → ℝ) (u : ι → ℝ) :
    ∑ i, m i * u i ^ 2 = ∑ i, ∑ j, (if i = j then m i else 0) * (u i * u j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    ring
  · intro j _ hji
    rw [if_neg (Ne.symm hji), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The square of a linear form, as a quadratic form. -/
lemma sq_linear_vendored (m : ι → ℝ) (u : ι → ℝ) :
    (∑ i, m i * u i) ^ 2 = ∑ i, ∑ j, (m i * m j) * (u i * u j) := by
  rw [pow_two, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A combination of three quadratic forms is the quadratic form of the combination. -/
lemma qf_comb_vendored (D E F : ι → ι → ℝ) (N T c d : ℝ) (u : ι → ℝ) :
    N * (T * (c * ∑ i, ∑ j, D i j * (u i * u j) - ∑ i, ∑ j, E i j * (u i * u j))
        + d * ∑ i, ∑ j, F i j * (u i * u j))
      = ∑ i, ∑ j, (N * (T * (c * D i j - E i j) + d * F i j)) * (u i * u j) := by
  have h : ∀ i j, (N * (T * (c * D i j - E i j) + d * F i j)) * (u i * u j)
      = N * T * c * (D i j * (u i * u j)) - N * T * (E i j * (u i * u j))
        + N * d * (F i j * (u i * u j)) := fun i j => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end certificate

/-- **A certificate proves the bound.** For a family on `Fin n` with integer masses `m`: positive integers `T`,
`N`, nonnegative integers `a_k` and integer vectors `v_k` with

  `N · (T (4q M − Bᵀ M B) + (q − 1)² m mᵀ) = Σ a_k v_k v_kᵀ`, entry by entry,

`B` the table and `M` the diagonal matrix of the masses. Then `N T (4q Σ m u² − Σ m (Bu)²)` is a sum of squares
whenever `Σ m u = 0`. -/
theorem HalfStepFamily.ramanujan_of_certificate_vendored {n r : ℕ} (F : HalfStepFamily (Fin n)) (m : Fin n → ℕ)
    (hm : ∀ i, F.mass i = (m i : ℝ)) (T N : ℤ) (hT : 0 < T) (hN : 0 < N) (a : Fin r → ℤ)
    (ha : ∀ k, 0 ≤ a k) (V : Fin r → Fin n → ℤ)
    (entry : ∀ i j : Fin n,
      N * (T * (4 * (F.q : ℤ) * (if i = j then (m i : ℤ) else 0)
            - ∑ k, (m k : ℤ) * (F.count k i : ℤ) * (F.count k j : ℤ))
          + ((F.q : ℤ) - 1) ^ 2 * ((m i : ℤ) * (m j : ℤ)))
        = ∑ k, a k * V k i * V k j) : F.Ramanujan := by
  intro u hu
  have hu' : ∑ i, (m i : ℝ) * u i = 0 := by
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by rw [hm i]
  have hgoal : ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      ≤ 4 * (F.q : ℝ) * ∑ i, (m i : ℝ) * u i ^ 2 := by
    have key : (N : ℝ) * ((T : ℝ) * (4 * (F.q : ℝ) * ∑ i, (m i : ℝ) * u i ^ 2
          - ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2)
          + ((F.q : ℝ) - 1) ^ 2 * (∑ i, (m i : ℝ) * u i) ^ 2)
        = ∑ k, (a k : ℝ) * (∑ i, (V k i : ℝ) * u i) ^ 2 := by
      rw [sum_sq_diag_vendored (fun i => (m i : ℝ)) u,
        sum_sq_linear_vendored (fun k => (m k : ℝ)) (fun k i => (F.count k i : ℝ)) u,
        sum_sq_linear_vendored (fun k => (a k : ℝ)) (fun k i => (V k i : ℝ)) u,
        sq_linear_vendored (fun i => (m i : ℝ)) u, qf_comb_vendored]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have e' : (N : ℝ) * ((T : ℝ) * (4 * (F.q : ℝ) * (if i = j then (m i : ℝ) else 0)
            - ∑ k, (m k : ℝ) * (F.count k i : ℝ) * (F.count k j : ℝ))
          + ((F.q : ℝ) - 1) ^ 2 * ((m i : ℝ) * (m j : ℝ)))
          = ∑ k, (a k : ℝ) * (V k i : ℝ) * (V k j : ℝ) := by
        exact_mod_cast entry i j
      rw [e']
    rw [hu', zero_pow two_ne_zero, mul_zero, add_zero] at key
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hrhs : 0 ≤ ∑ k, (a k : ℝ) * (∑ i, (V k i : ℝ) * u i) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast ha k) (sq_nonneg _)
    rw [← key] at hrhs
    have h1 := (mul_nonneg_iff_of_pos_left hNr).mp hrhs
    have h2 := (mul_nonneg_iff_of_pos_left hTr).mp h1
    linarith
  have e1 : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      = ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hm i]
  have e2 : ∑ i, F.mass i * u i ^ 2 = ∑ i, (m i : ℝ) * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hm i]
  rw [e1, e2]
  exact hgoal










theorem cert167N_pos_vendored : 0 < cert167N := by decide +kernel

theorem cert167a_nonneg_vendored : ∀ k, 0 ≤ cert167a k := by decide +kernel

/-- **The certificate at `(167, 2)`, entry by entry**: `N · G = Σ a_k v_k v_kᵀ`. -/
theorem cert167_entry_vendored : ∀ i j : Fin 15,
    cert167N * (83 * (4 * (level167_two.q : ℤ) * (if i = j then (mass167 i : ℤ) else 0)
          - ∑ k, (mass167 k : ℤ) * (level167_two.count k i : ℤ) * (level167_two.count k j : ℤ))
        + ((level167_two.q : ℤ) - 1) ^ 2 * ((mass167 i : ℤ) * (mass167 j : ℤ)))
      = ∑ k, cert167a k * cert167V k i * cert167V k j := by
  decide +kernel

/-- **The bound holds at level 167 for the half-steps of norm 2.** For an observable `u` of the fifteen classes
with weighted sum zero, `Σ m_i (B u)_i² ≤ 8 Σ m_i u_i²`: every eigenvalue of `B₂(167)` off the constants is at most
`2√2` in absolute value. The proof is the sum of squares of the certificate. -/
theorem level167_two_ramanujan_vendored : level167_two.Ramanujan :=
  level167_two.ramanujan_of_certificate_vendored mass167 (fun _ => rfl) 83 cert167N (by norm_num) cert167N_pos_vendored
    cert167a cert167a_nonneg_vendored cert167V cert167_entry_vendored

/-- **At level 167 the loss of a class observable contracts by `8/9` at every half-step of norm 2.** No
hypothesis. -/
theorem level167_two_sqLoss_vendored (u : Fin 15 → ℝ) :
    level167_two.walk.sqLoss (level167_two.walk.step u) ≤ 8 / 9 * level167_two.walk.sqLoss u := by
  have h1 := level167_two.sqLoss_step_le_vendored level167_two_ramanujan_vendored u
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h1

/-- **At level 167 the entropy of a distribution over the fifteen classes is dissipated at the rate
`(√2 − 1)²/3`** times the variance of its logarithm. No hypothesis. -/
theorem level167_two_dissipation_vendored (f : Fin 15 → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt 2 - 1) ^ 2 / 3 * level167_two.walk.var (fun i => Real.log (f i))
      ≤ level167_two.walk.dissipation f := by
  have h := level167_two.dissipation_ge_vendored level167_two_ramanujan_vendored f hf
  have e : (Real.sqrt ((level167_two.q : ℕ) : ℝ) - 1) ^ 2 / (((level167_two.q : ℕ) : ℝ) + 1)
      = (Real.sqrt 2 - 1) ^ 2 / 3 := by
    show (Real.sqrt ((2 : ℕ) : ℝ) - 1) ^ 2 / (((2 : ℕ) : ℝ) + 1) = _
    norm_num
  rwa [e] at h

/-! ### Level 167, half-steps of norm 3 -/






















theorem cert167N3_pos_vendored : 0 < cert167N3 := by decide +kernel

theorem cert167a3_nonneg_vendored : ∀ k, 0 ≤ cert167a3 k := by decide +kernel

/-- **The certificate at `(167, 3)`, entry by entry.** -/
theorem cert167_three_entry_vendored : ∀ i j : Fin 15,
    cert167N3 * (83 * (4 * (level167_three.q : ℤ) * (if i = j then (mass167 i : ℤ) else 0)
          - ∑ k, (mass167 k : ℤ) * (level167_three.count k i : ℤ) * (level167_three.count k j : ℤ))
        + ((level167_three.q : ℤ) - 1) ^ 2 * ((mass167 i : ℤ) * (mass167 j : ℤ)))
      = ∑ k, cert167a3 k * cert167V3 k i * cert167V3 k j := by
  decide +kernel

/-- **The bound holds at level 167 for the half-steps of norm 3**: `Σ m_i (B u)_i² ≤ 12 Σ m_i u_i²` off the
constants. Every eigenvalue of `B₃(167)` off the constants is at most `2√3` in absolute value. -/
theorem level167_three_ramanujan_vendored : level167_three.Ramanujan :=
  level167_three.ramanujan_of_certificate_vendored mass167 (fun _ => rfl) 83 cert167N3 (by norm_num)
    cert167N3_pos_vendored cert167a3 cert167a3_nonneg_vendored cert167V3 cert167_three_entry_vendored

/-- **At level 167 the loss of a class observable contracts by `3/4` at every half-step of norm 3.** No
hypothesis. -/
theorem level167_three_sqLoss_vendored (u : Fin 15 → ℝ) :
    level167_three.walk.sqLoss (level167_three.walk.step u) ≤ 3 / 4 * level167_three.walk.sqLoss u := by
  have h1 := level167_three.sqLoss_step_le_vendored level167_three_ramanujan_vendored u
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h1

/-- **At level 167, norm 3, the entropy of a distribution over the fifteen classes is dissipated at the rate
`(√3 − 1)²/4`** times the variance of its logarithm: the thesis's gap `(√3 − 1)²` over the four half-steps. -/
theorem level167_three_dissipation_vendored (f : Fin 15 → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt 3 - 1) ^ 2 / 4 * level167_three.walk.var (fun i => Real.log (f i))
      ≤ level167_three.walk.dissipation f := by
  have h := level167_three.dissipation_ge_vendored level167_three_ramanujan_vendored f hf
  have e : (Real.sqrt ((level167_three.q : ℕ) : ℝ) - 1) ^ 2 / (((level167_three.q : ℕ) : ℝ) + 1)
      = (Real.sqrt 3 - 1) ^ 2 / 4 := by
    show (Real.sqrt ((3 : ℕ) : ℝ) - 1) ^ 2 / (((3 : ℕ) : ℝ) + 1) = _
    norm_num
  rwa [e] at h

end YangMills
