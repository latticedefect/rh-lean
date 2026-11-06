-- VENDORED from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases): the module laid out at Gate A as Plans.Nov01.OrderLadder, minus the
-- declarations frozen in ['Def_RH_Lattice_OrderLadder'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Vendor.Oct31.GaloisDickson_wave2
import Vendor.Oct31.CMOrders
import Definitions.Def_RH_Lattice_OrderLadder

/-!
# The order ladder: traces of elements of order 3, 4, 5, 6 (connect_groups, 2026-11-01)
Tom: "167 is not the whole story but it shows us the map". Dickson's ladder for the special projective image of a mod-`ℓ`
representation is `A₄` (order-3 elements) ⊂ `S₄` (order 4) ⊂ `A₅` (order 5) ⊂ `PSL₂(𝔽_q)`. The same ladder governs the finite
unit groups of the quaternion orders on the arithmetic side. This file puts the ladder into one statement, over any field `K`
and any `K`-algebra `A` in which `x² = t x − d`:

* a non-scalar `x` with `xⁿ` scalar has **normalised trace square `s = t²/d`** a root of
  `n = 3: s − 1`, `n = 4: s − 2`, `n = 5: s² − 3s + 1 = (s² + s − 1)(…)`, `n = 6: s − 3`
  (`proj_order_three_vendored/four/five/six`: `t² = d`, `t(t² − 2d) = 0`, `t⁴ − 3dt² + d² = 0`, `t(t² − d)(t² − 3d) = 0`);
* for `det = 1`, `x⁵ = 1`: `t² + t − 1 = 0`, and conversely (`sl2_pow_five_iff_vendored`): `A⁵ = 1 ↔ (t² + t − 1 = 0 ∨ A = 1)`;
* `SL₂(K)` has an element of order 5 iff `t² + t − 1` has a root in `K` (`exists_order_five_iff_golden_root_vendored`), and in `ZMod ℓ`
  iff `ℓ = 5 ∨ 5 ∣ ℓ² − 1` (`golden_root_zmod_iff_vendored`) — **exactly the side condition of the sealed `galoisImage_cases`'s `A₅` clause**;
* the quaternion algebra `ℍ[K, a, b]` obeys the same law with `t = trd`, `d = nrd` (`quat_mul_self_vendored`).
Mathlib only. Intake (not built).
-/

open Matrix
open scoped Quaternion

namespace RH.Connect.OrderLadder

section Core

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

lemma pow_three_of_vendored {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) :
    x ^ 3 = (t ^ 2 - d) • x - (t * d) • (1 : A) := by
  have : x ^ 3 = (x * x) * x := by noncomm_ring
  rw [this, h, sub_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, smul_sub]
  module

lemma pow_four_of_vendored {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) :
    x ^ 4 = (t ^ 3 - 2 * d * t) • x - (d * (t ^ 2 - d)) • (1 : A) := by
  have h3 := pow_three_of_vendored h
  have : x ^ 4 = x ^ 3 * x := by noncomm_ring
  rw [this, h3, sub_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, smul_sub]
  module

lemma pow_five_of_vendored {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) :
    x ^ 5 = (t ^ 4 - 3 * d * t ^ 2 + d ^ 2) • x - (d * (t ^ 3 - 2 * d * t)) • (1 : A) := by
  have h4 := pow_four_of_vendored h
  have : x ^ 5 = x ^ 4 * x := by noncomm_ring
  rw [this, h4, sub_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, smul_sub]
  module

lemma pow_six_of_vendored {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) :
    x ^ 6 = (t ^ 5 - 4 * d * t ^ 3 + 3 * d ^ 2 * t) • x - (d * (t ^ 4 - 3 * d * t ^ 2 + d ^ 2)) • (1 : A) := by
  have h5 := pow_five_of_vendored h
  have : x ^ 6 = x ^ 5 * x := by noncomm_ring
  rw [this, h5, sub_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, smul_sub]
  module

lemma lin_aux_vendored {x : A} {a e c : K} (hc : a • x - e • (1 : A) = c • (1 : A)) : a • x = (c + e) • (1 : A) := by
  have : a • x = (a • x - e • (1 : A)) + e • (1 : A) := by abel
  rw [this, hc]; module




lemma coeff_eq_zero_of_nonScalar_vendored [Nontrivial A] {x : A} (hx : NonScalar (K := K) x) {a b : K}
    (h : a • x = b • (1 : A)) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha
    apply hx (a⁻¹ * b)
    calc x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = (a⁻¹ * b) • (1 : A) := by rw [h, smul_smul]
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hb
  rw [zero_smul] at h
  have h1 : (1 : A) = 0 := by
    have : b⁻¹ • (b • (1 : A)) = b⁻¹ • 0 := by rw [← h]
    rwa [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at this
  exact one_ne_zero h1

variable [Nontrivial A] {x : A} {t d : K}

/-- **Projective order 3**: `t² = d`, i.e. normalised trace square `t²/d = 1`. -/
theorem proj_order_three_vendored (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x) {c : K}
    (hc : x ^ 3 = c • (1 : A)) : t ^ 2 - d = 0 := by
  rw [pow_three_of_vendored h] at hc
  have := coeff_eq_zero_of_nonScalar_vendored hx (a := t ^ 2 - d) (b := c + t * d)
    (lin_aux_vendored hc)
  exact this.1

/-- **Projective order 4**: `t(t² − 2d) = 0` (`t = 0` is order 2, `t² = 2d` is order 4). -/
theorem proj_order_four_vendored (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x) {c : K}
    (hc : x ^ 4 = c • (1 : A)) : t * (t ^ 2 - 2 * d) = 0 := by
  rw [pow_four_of_vendored h] at hc
  have := coeff_eq_zero_of_nonScalar_vendored hx (a := t ^ 3 - 2 * d * t) (b := c + d * (t ^ 2 - d))
    (lin_aux_vendored hc)
  linear_combination this.1

/-- **Projective order 5**: the normalised trace square `s = t²/d` satisfies `s² − 3s + 1 = 0`, i.e.
`s ∈ {φ², φ⁻²} = {(3 ± √5)/2}`. -/
theorem proj_order_five_vendored (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x) {c : K}
    (hc : x ^ 5 = c • (1 : A)) : t ^ 4 - 3 * d * t ^ 2 + d ^ 2 = 0 := by
  rw [pow_five_of_vendored h] at hc
  have := coeff_eq_zero_of_nonScalar_vendored hx (a := t ^ 4 - 3 * d * t ^ 2 + d ^ 2) (b := c + d * (t ^ 3 - 2 * d * t))
    (lin_aux_vendored hc)
  exact this.1

/-- Order 5 with the scalar: both coefficient equations. -/
theorem proj_order_five_full_vendored (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x) {c : K}
    (hc : x ^ 5 = c • (1 : A)) :
    t ^ 4 - 3 * d * t ^ 2 + d ^ 2 = 0 ∧ c + d * (t ^ 3 - 2 * d * t) = 0 := by
  rw [pow_five_of_vendored h] at hc
  exact coeff_eq_zero_of_nonScalar_vendored hx (a := t ^ 4 - 3 * d * t ^ 2 + d ^ 2) (b := c + d * (t ^ 3 - 2 * d * t))
    (lin_aux_vendored hc)

/-- **Projective order 6**: `t (t² − d)(t² − 3d) = 0`, so a projective order-6 element has `t² = 3d`. -/
theorem proj_order_six_vendored (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x) {c : K}
    (hc : x ^ 6 = c • (1 : A)) : t * (t ^ 2 - d) * (t ^ 2 - 3 * d) = 0 := by
  rw [pow_six_of_vendored h] at hc
  have := coeff_eq_zero_of_nonScalar_vendored hx (a := t ^ 5 - 4 * d * t ^ 3 + 3 * d ^ 2 * t)
    (b := c + d * (t ^ 4 - 3 * d * t ^ 2 + d ^ 2)) (lin_aux_vendored hc)
  linear_combination this.1

/-- The converse for order 5, with no non-scalar hypothesis: `t⁴ − 3dt² + d² = 0` makes `x⁵` scalar. -/
theorem pow_five_scalar_of_trace_vendored (h : x * x = t • x - d • (1 : A)) (ht : t ^ 4 - 3 * d * t ^ 2 + d ^ 2 = 0) :
    x ^ 5 = (-(d * (t ^ 3 - 2 * d * t))) • (1 : A) := by
  rw [pow_five_of_vendored h, ht, zero_smul, zero_sub, neg_smul]

end Core

/-! ## `SL₂` and `GL₂` over a field -/

section Matrices

variable {K : Type*} [Field K]

/-- Cayley–Hamilton for `2 × 2` matrices in the form used above. -/
theorem matrix_mul_self_vendored (M : Matrix (Fin 2) (Fin 2) K) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

theorem matrix_nonScalar_of_offdiag_vendored {M : Matrix (Fin 2) (Fin 2) K} (h : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1) :
    NonScalar (K := K) M := by
  intro r hr
  rcases h with h | h | h
  · apply h; have := congrFun (congrFun hr 0) 1; simpa using this
  · apply h; have := congrFun (congrFun hr 1) 0; simpa using this
  · apply h
    have h0 := congrFun (congrFun hr 0) 0
    have h1 := congrFun (congrFun hr 1) 1
    simp at h0 h1; rw [h0, h1]

/-- A matrix that is not of the form `r • 1` has an off-diagonal entry or unequal diagonal. -/
theorem matrix_nonScalar_iff_vendored (M : Matrix (Fin 2) (Fin 2) K) :
    NonScalar (K := K) M ↔ (M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1) := by
  refine ⟨fun h => ?_, matrix_nonScalar_of_offdiag_vendored⟩
  by_contra hc
  push Not at hc
  obtain ⟨h01, h10, hd⟩ := hc
  apply h (M 0 0)
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hd]

/-- **The golden trace of an order-5 element of `SL₂`, and its converse.** For `det A = 1` over a field:
`A⁵ = 1 ↔ (t² + t − 1 = 0 ∨ A = 1)`, `t = tr A`. -/
theorem sl2_pow_five_iff_vendored (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1) :
    A ^ 5 = 1 ↔ (A.trace ^ 2 + A.trace - 1 = 0 ∨ A = 1) := by
  have hCH : A * A = A.trace • A - (1 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [matrix_mul_self_vendored, hdet]
  constructor
  · intro h5
    by_cases hA1 : A = 1
    · exact Or.inr hA1
    left
    by_cases hns : NonScalar (K := K) A
    · obtain ⟨h4, hb⟩ := proj_order_five_full_vendored hCH hns (c := 1) (by rw [h5, one_smul])
      have h2 : (A.trace ^ 2 + A.trace - 1) * (A.trace ^ 2 - A.trace - 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · -- the scalar equation `1 + t³ − 2t = 0 = (t − 1)(t² + t − 1)`
        have h3 : (A.trace - 1) * (A.trace ^ 2 + A.trace - 1) = 0 := by linear_combination hb
        rcases mul_eq_zero.mp h3 with h4 | h4
        · have ht1 : A.trace = 1 := by linear_combination h4
          rw [ht1] at h; norm_num at h
        · exact h4
    · -- A is scalar `r • 1`, det = r² = 1, A⁵ = r⁵ = 1, so r = 1
      exfalso
      unfold NonScalar at hns; push Not at hns
      obtain ⟨r, hr⟩ := hns
      have hc2 : r ^ 2 = 1 := by
        have := hdet; rw [hr, det_smul, det_one] at this; simpa using this
      have hc5 : r ^ 5 = 1 := by
        have := congrFun (congrFun h5 0) 0
        rw [hr, smul_pow, one_pow] at this; simpa using this
      have hc : r = 1 := by
        have : r ^ 5 = r := by
          calc r ^ 5 = (r ^ 2) ^ 2 * r := by ring
          _ = r := by rw [hc2]; ring
        rw [hc5] at this; exact this.symm
      exact hA1 (by rw [hr, hc, one_smul])
  · rintro (h | h)
    · have h0 : A.trace ^ 4 - 3 * 1 * A.trace ^ 2 + 1 ^ 2 = 0 := by linear_combination (A.trace ^ 2 - A.trace - 1) * h
      have := pow_five_scalar_of_trace_vendored hCH h0
      rw [this]
      have : -(1 * (A.trace ^ 3 - 2 * 1 * A.trace)) = 1 := by linear_combination (-(A.trace) + 1) * h
      rw [this, one_smul]
    · rw [h, one_pow]

/-- Golden trace of an order-5 element (the statement of `GoldenFive.golden_trace_of_order_five_vendored`). -/
theorem golden_trace_of_order_five_vendored (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1) (h5 : A ^ 5 = 1) (h1 : A ≠ 1) :
    A.trace ^ 2 + A.trace - 1 = 0 :=
  ((sl2_pow_five_iff_vendored A hdet).1 h5).resolve_right h1




theorem companion_det_vendored (t : K) : (companion t).det = 1 := by simp [companion, det_fin_two]
theorem companion_trace_vendored (t : K) : (companion t).trace = t := by simp [companion, trace_fin_two]
theorem companion_ne_one_vendored (t : K) : companion t ≠ 1 := by
  intro h; have := congrFun (congrFun h 0) 1; simp [companion] at this

/-- **`SL₂(K)` has an element of order 5 exactly when the golden polynomial has a root in `K`.** -/
theorem exists_order_five_iff_golden_root_vendored :
    (∃ A : Matrix (Fin 2) (Fin 2) K, A.det = 1 ∧ A ^ 5 = 1 ∧ A ≠ 1) ↔ ∃ t : K, t ^ 2 + t - 1 = 0 := by
  constructor
  · rintro ⟨A, hd, h5, h1⟩
    exact ⟨A.trace, golden_trace_of_order_five_vendored A hd h5 h1⟩
  · rintro ⟨t, ht⟩
    exact ⟨companion t, companion_det_vendored t, ((sl2_pow_five_iff_vendored _ (companion_det_vendored t)).2 (Or.inl (by rw [companion_trace_vendored]; exact ht))),
      companion_ne_one_vendored t⟩

/-- **Projective order 5 in `GL₂`.** If `M⁵` is scalar and `M` is not, then `tr⁴ − 3·det·tr² + det² = 0`. -/
theorem gl2_projective_order_five_vendored (M : Matrix (Fin 2) (Fin 2) K) (hns : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1)
    {c : K} (h5 : M ^ 5 = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    M.trace ^ 4 - 3 * M.det * M.trace ^ 2 + M.det ^ 2 = 0 :=
  proj_order_five_vendored (matrix_mul_self_vendored M) (matrix_nonScalar_of_offdiag_vendored hns) h5

/-- The Hecke-golden identity: if `λ² + λ − 1 = 0` then `λ⁴ − 3pλ² + p² = (p − 1)(3λ + p − 2)`. So a Frobenius element
with trace `λ` and determinant `p ≠ 1` has projective order 5 only if `3λ = 2 − p` (e.g. never for `p = 2` unless `3 = 0`). -/
theorem golden_hecke_projective_vendored {R : Type*} [CommRing R] (lam p : R) (h : lam ^ 2 + lam - 1 = 0) :
    lam ^ 4 - 3 * p * lam ^ 2 + p ^ 2 = (p - 1) * (3 * lam + p - 2) := by
  linear_combination (lam ^ 2 - lam + 2 - 3 * p) * h

end Matrices


/-! ## The abstract statement, and quaternion algebras -/

section Abstract

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Nontrivial A]

/-- **Golden trace, abstract form.** If `x² = t x − 1`, `x⁵ = 1`, `x ≠ 1`, and a scalar `x = r·1` has `r² = 1`
(the norm-one hypothesis), then `t² + t − 1 = 0`. -/
theorem golden_of_order_five_vendored {x : A} {t : K} (h : x * x = t • x - (1 : K) • (1 : A)) (h5 : x ^ 5 = 1) (h1 : x ≠ 1)
    (hsc : ∀ r : K, x = r • (1 : A) → r ^ 2 = 1) : t ^ 2 + t - 1 = 0 := by
  by_cases hns : NonScalar (K := K) x
  · obtain ⟨h4, hb⟩ := proj_order_five_full_vendored h hns (c := 1) (by rw [h5, one_smul])
    have h2 : (t ^ 2 + t - 1) * (t ^ 2 - t - 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · have h3 : (t - 1) * (t ^ 2 + t - 1) = 0 := by linear_combination hb
      rcases mul_eq_zero.mp h3 with h4 | h4
      · have ht1 : t = 1 := by linear_combination h4
        rw [ht1] at h; norm_num at h
      · exact h4
  · exfalso
    unfold NonScalar at hns; push Not at hns
    obtain ⟨r, hr⟩ := hns
    have hc2 := hsc r hr
    have hc5 : r ^ 5 = 1 := by
      have h5' : (r ^ 5) • (1 : A) = (1 : K) • (1 : A) :=
        calc (r ^ 5) • (1 : A) = (r • (1 : A)) ^ 5 := by rw [smul_pow, one_pow]
          _ = x ^ 5 := by rw [hr]
          _ = (1 : K) • (1 : A) := by rw [h5, one_smul]
      exact (smul_left_injective K (one_ne_zero (α := A)) h5')
    have hc : r = 1 := by
      have : r ^ 5 = r := by
        calc r ^ 5 = (r ^ 2) ^ 2 * r := by ring
        _ = r := by rw [hc2]; ring
      rw [hc5] at this; exact this.symm
    exact h1 (by rw [hr, hc, one_smul])

end Abstract

section Quaternions

variable {K : Type*} [Field K] (a b : K)






/-- **Cayley–Hamilton for `ℍ[K, a, b]`**: `x² = trd(x)·x − nrd(x)`. -/
theorem quat_mul_self_vendored (x : ℍ[K, a, b]) :
    x * x = qtrd a b x • x - qnrd a b x • (1 : ℍ[K, a, b]) := by
  ext <;> simp [qtrd, qnrd] <;> ring

/-- The same ladder holds for quaternion algebras: a norm-one element of order 5 has golden reduced trace. -/
theorem quat_golden_of_order_five_vendored (x : ℍ[K, a, b]) (hn : qnrd a b x = 1) (h5 : x ^ 5 = 1) (h1 : x ≠ 1) :
    qtrd a b x ^ 2 + qtrd a b x - 1 = 0 := by
  have hx := quat_mul_self_vendored a b x
  rw [hn] at hx
  refine golden_of_order_five_vendored hx h5 h1 ?_
  intro r hr
  have := hn
  have h0 : x.re = r := by have := congrArg QuaternionAlgebra.re hr; simpa using this
  have h1' : x.imI = 0 := by have := congrArg QuaternionAlgebra.imI hr; simpa using this
  have h2' : x.imJ = 0 := by have := congrArg QuaternionAlgebra.imJ hr; simpa using this
  have h3' : x.imK = 0 := by have := congrArg QuaternionAlgebra.imK hr; simpa using this
  simp only [qnrd, h0, h1', h2', h3'] at this
  linear_combination this

/-- Conversely, golden reduced trace and norm one give order dividing 5. -/
theorem quat_pow_five_of_golden_vendored (x : ℍ[K, a, b]) (hn : qnrd a b x = 1)
    (ht : qtrd a b x ^ 2 + qtrd a b x - 1 = 0) : x ^ 5 = 1 := by
  have hx := quat_mul_self_vendored a b x
  rw [hn] at hx
  have h0 : qtrd a b x ^ 4 - 3 * 1 * qtrd a b x ^ 2 + 1 ^ 2 = 0 := by
    linear_combination (qtrd a b x ^ 2 - qtrd a b x - 1) * ht
  rw [pow_five_scalar_of_trace_vendored hx (by simpa using h0)]
  have : -(1 * (qtrd a b x ^ 3 - 2 * 1 * qtrd a b x)) = (1 : K) := by
    linear_combination (-(qtrd a b x) + 1) * ht
  rw [this, one_smul]

end Quaternions




theorem icosian5_nrd_vendored : qnrd (-1) (-1) icosian5 = 1 := by
  have h : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  simp only [qnrd, icosian5]
  linear_combination (1 / 2 : ℝ) * h

theorem icosian5_pow_five_vendored : icosian5 ^ 5 = 1 := by
  refine quat_pow_five_of_golden_vendored (-1) (-1) icosian5 icosian5_nrd_vendored ?_
  have h : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  simp only [qtrd, icosian5]
  linear_combination h

theorem icosian5_ne_one_vendored : icosian5 ≠ 1 := by
  intro h
  have := congrArg QuaternionAlgebra.imJ h
  simp [icosian5] at this

/-! ## `SL₂(𝔽_ℓ)`: an element of order 5 exists iff Dickson's `A₅` side condition holds -/

section ZModFacts

theorem golden_root_iff_isSquare_five_vendored {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ t : ZMod p, t ^ 2 + t - 1 = 0) ↔ IsSquare (5 : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨2 * t + 1, by linear_combination (-4 : ZMod p) * ht⟩
  · rintro ⟨y, hy⟩
    refine ⟨(y - 1) / 2, ?_⟩
    field_simp
    linear_combination (-1 : ZMod p) * hy

theorem isSquare_natCast_zmod5_vendored : ∀ m < 5, m ≠ 0 → (IsSquare ((m : ℕ) : ZMod 5) ↔ (m = 1 ∨ m = 4)) := by decide

theorem zmod5_golden_vendored : ((2 : ZMod 5)) ^ 2 + 2 - 1 = 0 := by decide

theorem isSquare_five_iff_mod_five_vendored {p : ℕ} [hp : Fact p.Prime] (h5 : 5 < p) :
    IsSquare (5 : ZMod p) ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) (by omega)
  have hc : ((5 : ℕ) : ZMod p) = 5 := by norm_num
  rw [hc] at h
  rw [← h, ← ZMod.natCast_mod p 5]
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hne : p % 5 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 (Nat.dvd_of_mod_eq_zero h0); omega
  exact isSquare_natCast_zmod5_vendored _ hlt hne

theorem five_dvd_sq_sub_one_iff_vendored (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 5 ∣ ℓ ^ 2 - 1 ↔ (ℓ % 5 = 1 ∨ ℓ % 5 = 4) := by
  have h1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  rw [Nat.dvd_iff_mod_eq_zero]
  have hm : ℓ ^ 2 % 5 = (ℓ % 5) ^ 2 % 5 := Nat.pow_mod _ _ _
  have hlt : ℓ % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : ℓ % 5 <;> omega

/-- **The golden polynomial has a root mod `ℓ` iff `ℓ = 5` or `5 ∣ ℓ² − 1`** — Dickson's `A₅` side condition. -/
theorem golden_root_zmod_iff_vendored (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ↔ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1) := by
  have hpos : 1 ≤ ℓ := hℓ.out.one_lt.le
  by_cases h2 : ℓ = 2
  · subst h2
    constructor
    · rintro ⟨t, ht⟩; revert t; decide +revert
    · rintro (h | h) <;> omega
  by_cases h3 : ℓ = 3
  · subst h3
    constructor
    · rintro ⟨t, ht⟩; revert t; decide +revert
    · rintro (h | h) <;> omega
  by_cases h5 : ℓ = 5
  · subst h5
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨2, zmod5_golden_vendored⟩⟩
  have h6 : 5 < ℓ := by
    have := hℓ.out.two_le
    rcases Nat.lt_or_ge 5 ℓ with h | h
    · exact h
    · interval_cases ℓ <;> first | omega | exact absurd hℓ.out (by norm_num)
  rw [golden_root_iff_isSquare_five_vendored h2, isSquare_five_iff_mod_five_vendored h6, five_dvd_sq_sub_one_iff_vendored ℓ hpos]
  constructor
  · intro h; exact Or.inr h
  · rintro (h | h)
    · omega
    · exact h

/-- **`SL₂(𝔽_ℓ)` has an element of order 5 iff `ℓ = 5 ∨ 5 ∣ ℓ² − 1`.** -/
theorem exists_order_five_zmod_iff_vendored (ℓ : ℕ) [Fact ℓ.Prime] :
    (∃ A : Matrix (Fin 2) (Fin 2) (ZMod ℓ), A.det = 1 ∧ A ^ 5 = 1 ∧ A ≠ 1) ↔ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1) :=
  exists_order_five_iff_golden_root_vendored.trans (golden_root_zmod_iff_vendored ℓ)

/-- **Golden primes, Dickson's `A₅` clause and the H₄ exponent classes are one condition.** For a prime `ℓ > 5`:
the golden polynomial has a root mod `ℓ` iff `5 ∣ ℓ² − 1` iff `ℓ mod 30 ∈ {1, 11, 19, 29}` (the H₄ exponents,
`E8Arithmetic.h4Exponents`). -/
theorem golden_root_iff_mod_thirty_vendored (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (h5 : 5 < ℓ) :
    (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ↔ ℓ % 30 ∈ ({1, 11, 19, 29} : Finset ℕ) := by
  rw [golden_root_zmod_iff_vendored, five_dvd_sq_sub_one_iff_vendored ℓ hℓ.out.one_lt.le]
  have h2 : ¬ 2 ∣ ℓ := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ.out).1 h; omega
  have h3 : ¬ 3 ∣ ℓ := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ.out).1 h; omega
  have h5' : ¬ 5 ∣ ℓ := fun h => by have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hℓ.out).1 h; omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end ZModFacts


/-! ## Wiring into the sealed `galoisImage_cases`
`specialProjImage ρ` is the image in `PSL₂(𝔽_ℓ)` of those `ρ σ` that lie in `SL₂` (determinant `1`; for a Galois
representation on `E[ℓ]` these are the `σ` fixing `ζ_ℓ`, e.g. Frobenius at `p ≡ 1 mod ℓ`). If that group is `A₅`, it
has an element of order 5 (Cauchy); a lift `B ∈ SL₂` has `B⁵ ∈ {±1}` and `B ≠ ±1`, so by `gl2_projective_order_five_vendored`
the trace satisfies `t⁴ − 3t² + 1 = 0 = (t² + t − 1)(t² − t − 1)`, i.e. the golden polynomial has a root in `𝔽_ℓ`.
This re-derives the `A₅` side condition `ℓ = 5 ∨ 5 ∣ ℓ² − 1` of the sealed theorem from the `A₅` clause alone, and adds the
witness `σ`. -/

section Wiring

open RH.Wiring

theorem exists_order_five_alt_vendored : ∃ x : alternatingGroup (Fin 5), orderOf x = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply exists_prime_orderOf_dvd_card' 5
  rw [Nat.card_eq_fintype_card, card_alternatingGroup]
  simp [Nat.factorial]

/-- **An `A₅` special projective image carries an element with golden normalised trace.** -/
theorem a5_image_golden_vendored {G : Type*} [Group G] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (ρ : G →* GL (Fin 2) (ZMod ℓ))
    (h : Nonempty (specialProjImage ρ ≃* alternatingGroup (Fin 5))) :
    ∃ σ : G, (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
      (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 4 - 3 * (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 2 + 1 = 0 := by
  obtain ⟨e⟩ := h
  obtain ⟨x, hx⟩ := exists_order_five_alt_vendored
  set g : specialProjImage ρ := e.symm x with hg
  have hg5 : orderOf g = 5 := by rw [hg, MulEquiv.orderOf_eq]; exact hx
  have hg5' : orderOf (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ)) = 5 := by
    rw [Subgroup.orderOf_coe]; exact hg5
  obtain ⟨B, hBmem, hB⟩ := Subgroup.mem_map.mp g.2
  obtain ⟨σ, hσ⟩ := (Subgroup.mem_comap.mp hBmem)
  have hBmat : (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
    have := congrArg (fun u : GL (Fin 2) (ZMod ℓ) => (u : Matrix (Fin 2) (Fin 2) (ZMod ℓ))) hσ
    simpa using this.symm
  -- `B⁵` is central
  have h5 : (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ))) (B ^ 5)) = 1 := by
    rw [map_pow, hB]; rw [← hg5']; exact pow_orderOf_eq_one _
  have hcent : B ^ 5 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ)) :=
    (QuotientGroup.eq_one_iff _).1 h5
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hcent
  have hpow : (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) ^ 5 = r • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
    have := hr
    rw [Matrix.SpecialLinearGroup.coe_pow] at this
    rw [← this]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  -- `B` is not scalar, else `g = 1`
  have hns : B ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ)) := by
    intro hB1
    have : (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ))) B) = 1 :=
      (QuotientGroup.eq_one_iff _).2 hB1
    rw [hB] at this
    have h1 : orderOf (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ)) = 1 := by
      rw [this, orderOf_one]
    rw [hg5'] at h1; omega
  have hoff : (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 1 ≠ 0 ∨ (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 0 ≠ 0 ∨
      (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0 ≠ (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h01, h10, hd⟩ := hcon
    apply hns
    refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨(B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0, ?_, ?_⟩
    · have hdet := B.2
      rw [det_fin_two, h01, h10, ← hd] at hdet
      simpa [sq] using (by linear_combination hdet : (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0 * (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0 = 1)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, hd]
  refine ⟨σ, ?_, ?_⟩
  · rw [← hBmat]; exact B.2
  · rw [← hBmat]
    have := gl2_projective_order_five_vendored (B : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) hoff hpow
    rw [B.2] at this
    linear_combination this

/-- A root of `t⁴ − 3t² + 1` yields a root of `t² + t − 1` (`t` or `−t`). -/
theorem golden_root_of_quartic_vendored {K : Type*} [Field K] (t : K) (h : t ^ 4 - 3 * t ^ 2 + 1 = 0) :
    ∃ u : K, u ^ 2 + u - 1 = 0 := by
  have : (t ^ 2 + t - 1) * (t ^ 2 - t - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ⟨t, h1⟩
  · exact ⟨-t, by linear_combination h1⟩

/-- **Dickson's `A₅` clause, strengthened by the order ladder.** For `ρ : G →* GL₂(𝔽_ℓ)`, an `A₅` special projective image
forces a golden root in `𝔽_ℓ` and an element `σ` of determinant 1 whose trace is a root of `t⁴ − 3t² + 1`. -/
theorem a5_image_golden_root_vendored {G : Type*} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (ρ : G →* GL (Fin 2) (ZMod ℓ))
    (h : Nonempty (specialProjImage ρ ≃* alternatingGroup (Fin 5))) :
    (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ∧ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1) := by
  obtain ⟨σ, -, hσ⟩ := a5_image_golden_vendored ℓ ρ h
  have hroot := golden_root_of_quartic_vendored _ hσ
  exact ⟨hroot, (golden_root_zmod_iff_vendored ℓ).1 hroot⟩

/-- **The composite statement for elliptic curves over `ℚ`**: the sealed Dickson trichotomy for `Gal(ℚ̄/ℚ)` on `E[ℓ]`, with
the `A₅` branch carrying the golden witness. -/
theorem galoisImage_cases_Q_golden_vendored (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Group.IsSolvable (specialProjImage (galoisRepQ E ℓ)) ∨ specialProjImage (galoisRepQ E ℓ) = ⊤ ∨
      (Nonempty (specialProjImage (galoisRepQ E ℓ) ≃* alternatingGroup (Fin 5)) ∧
        (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ∧
        ∃ σ, (galoisRepQ E ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
          (galoisRepQ E ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 4 -
            3 * (galoisRepQ E ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 2 + 1 = 0) := by
  rcases galoisImage_cases_Q_vendored E ℓ hℓ2 with h | h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, (a5_image_golden_root_vendored ℓ _ h).1, a5_image_golden_vendored ℓ _ h⟩)

end Wiring


/-! ## The arithmetic side: unit groups of quaternion orders over `ℚ` stop at order 4 and 6, never 5
The `A₄`, `S₄` rungs are visible as units of the CM orders of `CMOrders` (`j = 0`: `ω`, order 3, trace `−1`; `j = 1728`:
`i`, order 4, trace `0`). The `A₅` rung is not: a quaternion algebra over `ℚ` has no norm-one element of order 5, since the
golden polynomial `t² + t − 1` has discriminant `5`, not a rational square. The golden operator on the Brandt module
lives in the Hecke algebra (coefficients in `ℚ(√5)`), not in the automorphism groups of the supersingular curves; order 5
needs the icosians, a quaternion algebra over `ℚ(√5)`. -/

section CM

open RH.Thesis.Ricci.CMOrders

theorem not_isSquare_five_rat_vendored : ¬ IsSquare (5 : ℚ) := by
  intro h
  have h' : IsSquare (5 : ℕ) := (Rat.isSquare_natCast_iff (n := 5)).1 (by exact_mod_cast h)
  obtain ⟨r, hr⟩ := h'
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem no_golden_root_rat_vendored : ¬ ∃ t : ℚ, t ^ 2 + t - 1 = 0 := by
  rintro ⟨t, ht⟩
  exact not_isSquare_five_rat_vendored ⟨2 * t + 1, by linear_combination (-4 : ℚ) * ht⟩

/-- No quaternion algebra over `ℚ` has a norm-one element of order 5. -/
theorem no_order_five_quaternion_Q_vendored (a b : ℚ) (x : ℍ[ℚ, a, b]) (hn : QuaternionAlgebra.nrd x = 1)
    (h5 : x ^ 5 = 1) : x = 1 := by
  by_contra h1
  exact no_golden_root_rat_vendored ⟨_, quat_golden_of_order_five_vendored a b x hn h5 h1⟩

/-- No quaternion algebra over `ℚ` has an element of projective order 5 (non-scalar, `x⁵` scalar) and nonzero norm. -/
theorem no_projective_order_five_quaternion_Q_vendored (a b : ℚ) (x : ℍ[ℚ, a, b]) (hd : QuaternionAlgebra.nrd x ≠ 0)
    (hns : NonScalar (K := ℚ) x) {c : ℚ} (h5 : x ^ 5 = c • (1 : ℍ[ℚ, a, b])) : False := by
  have h := proj_order_five_vendored (quat_mul_self_vendored a b x) hns h5
  apply not_isSquare_five_rat_vendored
  refine ⟨(2 * qtrd a b x ^ 2 - 3 * qnrd a b x) / qnrd a b x, ?_⟩
  have hd' : qnrd a b x ≠ 0 := hd
  field_simp
  linear_combination (-4 : ℚ) * h

/-- `ω` of the `j = 0` order: order 3, reduced trace `−1` (the `A₄` rung). -/
theorem omega0_rung_three_vendored (m : ℤ) : omega0 m ^ 3 = 1 ∧ omega0 m ≠ 1 ∧ QuaternionAlgebra.trd (omega0 m) = -1 :=
  ⟨by rw [pow_three]; simpa [mul_assoc] using omega0_cube m, omega0_ne_one m, trd_omega0 m⟩

/-- `i` of the `j = 1728` order: order 4, reduced trace `0` (the `S₄` rung). -/
theorem iB_rung_four_vendored (m : ℤ) : iB m ^ 4 = 1 ∧ iB m ^ 2 ≠ 1 ∧ QuaternionAlgebra.trd (iB m) = 0 := by
  refine ⟨?_, ?_, trd_iB m⟩
  · have h := iB_sq m
    calc iB m ^ 4 = (iB m * iB m) * (iB m * iB m) := by noncomm_ring
      _ = 1 := by rw [h]; simp
  · intro h
    have h2 : iB m ^ 2 = -1 := by rw [pow_two]; exact iB_sq m
    rw [h2] at h
    have := congrArg QuaternionAlgebra.re h
    norm_num at this

/-- At `p = 167 = 3·55 + 2 = 4·41 + 3` both CM orders are present (`Λ₀(55)`, `Λ₁(41)`), with `nrd jA = p`, `nrd jB = p`. -/
theorem cm_orders_at_167_vendored :
    QuaternionAlgebra.nrd (jA 55) = 167 ∧ QuaternionAlgebra.nrd (jB 41) = 167 := by
  refine ⟨?_, ?_⟩
  · rw [nrd_jA]; norm_num
  · rw [nrd_jB]; norm_num

end CM


/-! ## The thesis's electron curve `E₁₉₇ = 197a1 : y² + y = x³ − 5x + 4`
(`thesis_final/lean/Framework/Brandt/CoxeterFrobenius.lean`; its Frobenius traces are recomputed in `CoxeterFrobenius.lean`.)
It is an elliptic curve over `ℚ` (`Δ = 197`), so the golden-strengthened Dickson trichotomy applies to it at every odd `ℓ`. -/

section E197

open WeierstrassCurve










/-- **Dickson for the electron curve, with the golden witness in the `A₅` branch.** -/
theorem E197_galois_cases_vendored (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Group.IsSolvable (RH.Wiring.specialProjImage (RH.Wiring.galoisRepQ E197 ℓ)) ∨
      RH.Wiring.specialProjImage (RH.Wiring.galoisRepQ E197 ℓ) = ⊤ ∨
      (Nonempty (RH.Wiring.specialProjImage (RH.Wiring.galoisRepQ E197 ℓ) ≃* alternatingGroup (Fin 5)) ∧
        (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ∧
        ∃ σ, (RH.Wiring.galoisRepQ E197 ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
          (RH.Wiring.galoisRepQ E197 ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 4 -
            3 * (RH.Wiring.galoisRepQ E197 ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 2 + 1 = 0) :=
  galoisImage_cases_Q_golden_vendored E197 ℓ hℓ2

end E197

end RH.Connect.OrderLadder
