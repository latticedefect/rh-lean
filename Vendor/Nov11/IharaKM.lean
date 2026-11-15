-- VENDORED from intake/raw/plans_2026-11-11/ihara_km/IharaKM.lean@36bd3202 (whole file; commit 36bd3202, plans 2026-11-11/ihara km: IharaKM): the module laid out at Gate A as Plans.Nov11.IharaKM, minus the
-- declarations frozen in ['Def_U63_IharaKM'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Definitions.Def_U63_IharaKM

/-!
# The extended Ihara zeta function and the graph Kazakov–Migdal model

Matsuura–Ohta, *Kazakov–Migdal model on the graph and Ihara zeta function* (arXiv:2204.06424, JHEP 2022), §2.4
and §3.2. On a finite graph with an invertible `K × K` matrix `X e` on every edge:

* `W` is the non-backtracking edge matrix with the transports `X e` (forward) and `(X e)⁻¹` (backward) as blocks, `A`
  the twisted adjacency matrix and `D` the degree matrix (their (2.9), (2.12)); the extended Ihara zeta function is
  `ζ_G(u; X) = det(1 − u W)⁻¹` (their (2.8)).
* `extended_ihara` is their (2.11):
  `(1 − u²)^{K·n_V} · det(1 − u W) = (1 − u²)^{K·n_E} · det(1 − u A + u² (D − 1))`.
* The graph Kazakov–Migdal model integrates out its adjoint scalars to `det(M − q A_U)^{−1/2}` with
  `X e = U e ⊗ U e†` (their (3.8)); at the tuning `m_v² = 1 + (deg v − 1) q²` (their (3.9)) the operator
  `M − q A_U` is the Ihara–Bass operator (`kmMass_sub`), so `det(M − q A_U)` is a power of `1 − q²` times
  `ζ_G(q; U)⁻¹` (`gKM_det_eq_ihara`, `gKM_det_mul_zeta`, and `gKM_unitary` for unitary links).

The Gaussian integral over the scalars and the Haar integral over the links are not formalised here.
-/

set_option autoImplicit false
noncomputable section

namespace RH.IharaKM

open Matrix
open scoped Kronecker




variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E)

section Defs

variable (𝕜)







variable (κ)







end Defs

variable (X : E → Matrix κ κ 𝕜)






















/-! ### The entries -/

theorem Xh_mul_one_kron_apply_vendored {E' : Type*} [Fintype E'] (M : Matrix E E' 𝕜) (i j : κ) (e : E) (e' : E') :
    (Xh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ M)) (i, e) (j, e') = X e i j * M e e' := by
  simp [Xh, mul_apply, blockDiagonal_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]

theorem Yh_mul_one_kron_apply_vendored {E' : Type*} [Fintype E'] (M : Matrix E E' 𝕜) (i j : κ) (e : E) (e' : E') :
    (Yh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ M)) (i, e) (j, e') = (X e)⁻¹ i j * M e e' := by
  simp [Yh, mul_apply, blockDiagonal_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]

omit [Fintype E] [DecidableEq E] in
theorem It_mul_Is_transpose_vendored (e e' : E) :
    (It 𝕜 G * (Is 𝕜 G)ᵀ) e e' = if G.t e = G.s e' then 1 else 0 := by
  simp [It, Is, mul_apply, eq_comm]

omit [Fintype E] [DecidableEq E] in
theorem It_mul_It_transpose_vendored (e e' : E) :
    (It 𝕜 G * (It 𝕜 G)ᵀ) e e' = if G.t e = G.t e' then 1 else 0 := by
  simp [It, mul_apply, eq_comm]

omit [Fintype E] [DecidableEq E] in
theorem Is_mul_Is_transpose_vendored (e e' : E) :
    (Is 𝕜 G * (Is 𝕜 G)ᵀ) e e' = if G.s e = G.s e' then 1 else 0 := by
  simp [Is, mul_apply, eq_comm]

omit [Fintype E] [DecidableEq E] in
theorem Is_mul_It_transpose_vendored (e e' : E) :
    (Is 𝕜 G * (It 𝕜 G)ᵀ) e e' = if G.s e = G.t e' then 1 else 0 := by
  simp [It, Is, mul_apply, eq_comm]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem one_kron_mul_transpose_vendored (M N : Matrix E V 𝕜) :
    ((1 : Matrix κ κ 𝕜) ⊗ₖ M) * ((1 : Matrix κ κ 𝕜) ⊗ₖ N)ᵀ = (1 : Matrix κ κ 𝕜) ⊗ₖ (M * Nᵀ) := by
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, one_mul]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem one_kron_transpose_mul_vendored (M N : Matrix E V 𝕜) :
    ((1 : Matrix κ κ 𝕜) ⊗ₖ M)ᵀ * ((1 : Matrix κ κ 𝕜) ⊗ₖ N) = (1 : Matrix κ κ 𝕜) ⊗ₖ (Mᵀ * N) := by
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, one_mul]

theorem En_mul_St_transpose_vendored :
    En G X * (St 𝕜 κ G)ᵀ =
      fromBlocks (Xh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ (It 𝕜 G * (Is 𝕜 G)ᵀ)))
        (Xh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ (It 𝕜 G * (It 𝕜 G)ᵀ)))
        (Yh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ (Is 𝕜 G * (Is 𝕜 G)ᵀ)))
        (Yh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ (Is 𝕜 G * (It 𝕜 G)ᵀ))) := by
  rw [En, St, transpose_fromRows, fromRows_mul_fromCols, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, one_kron_mul_transpose_vendored, one_kron_mul_transpose_vendored, one_kron_mul_transpose_vendored,
    one_kron_mul_transpose_vendored]

/-- Forward to forward: `X e` when `e` ends where `e'` starts. -/
theorem W_ff_vendored (i j : κ) (e e' : E) :
    W G X (Sum.inl (i, e)) (Sum.inl (j, e')) = if G.t e = G.s e' then X e i j else 0 := by
  rw [W, En_mul_St_transpose_vendored, Matrix.sub_apply, fromBlocks_apply₁₁, J, fromBlocks_apply₁₁,
    Xh_mul_one_kron_apply_vendored, It_mul_Is_transpose_vendored]
  simp

/-- Forward `e` to reversed `e'` (which starts at `t e'`): `X e` when `t e = t e'` and `e' ≠ e` (no backtracking). -/
theorem W_fb_vendored (i j : κ) (e e' : E) :
    W G X (Sum.inl (i, e)) (Sum.inr (j, e')) = if G.t e = G.t e' ∧ e' ≠ e then X e i j else 0 := by
  rw [W, En_mul_St_transpose_vendored, Matrix.sub_apply, fromBlocks_apply₁₂, J, fromBlocks_apply₁₂,
    Xh_mul_one_kron_apply_vendored, It_mul_It_transpose_vendored, Xh, blockDiagonal_apply]
  by_cases h : e' = e
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Reversed `e` (which ends at `s e`) to forward `e'`: `(X e)⁻¹` when `s e = s e'` and `e' ≠ e`. -/
theorem W_bf_vendored (i j : κ) (e e' : E) :
    W G X (Sum.inr (i, e)) (Sum.inl (j, e')) = if G.s e = G.s e' ∧ e' ≠ e then (X e)⁻¹ i j else 0 := by
  rw [W, En_mul_St_transpose_vendored, Matrix.sub_apply, fromBlocks_apply₂₁, J, fromBlocks_apply₂₁,
    Yh_mul_one_kron_apply_vendored, Is_mul_Is_transpose_vendored, Yh, blockDiagonal_apply]
  by_cases h : e' = e
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Reversed to reversed: `(X e)⁻¹` when `s e = t e'`. -/
theorem W_bb_vendored (i j : κ) (e e' : E) :
    W G X (Sum.inr (i, e)) (Sum.inr (j, e')) = if G.s e = G.t e' then (X e)⁻¹ i j else 0 := by
  rw [W, En_mul_St_transpose_vendored, Matrix.sub_apply, fromBlocks_apply₂₂, J, fromBlocks_apply₂₂,
    Yh_mul_one_kron_apply_vendored, Is_mul_It_transpose_vendored]
  simp

omit [DecidableEq V] in
theorem kron_transpose_mul_Xh_apply_vendored (M N : Matrix E V 𝕜) (i j : κ) (v v' : V) :
    (((1 : Matrix κ κ 𝕜) ⊗ₖ M)ᵀ * (Xh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ N))) (i, v) (j, v') =
      ∑ e, M e v * (X e i j * N e v') := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, kroneckerMap_apply, Xh_mul_one_kron_apply_vendored, one_apply]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [DecidableEq V] in
theorem kron_transpose_mul_Yh_apply_vendored (M N : Matrix E V 𝕜) (i j : κ) (v v' : V) :
    (((1 : Matrix κ κ 𝕜) ⊗ₖ M)ᵀ * (Yh X * ((1 : Matrix κ κ 𝕜) ⊗ₖ N))) (i, v) (j, v') =
      ∑ e, M e v * ((X e)⁻¹ i j * N e v') := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, kroneckerMap_apply, Yh_mul_one_kron_apply_vendored, one_apply]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- `A(v, v') = Σ_{e : v → v'} X e + Σ_{e : v' → v} (X e)⁻¹`, blockwise (Matsuura–Ohta (2.12)). -/
theorem A_apply_vendored (i j : κ) (v v' : V) :
    A G X (i, v) (j, v') =
      ∑ e, ((if G.s e = v ∧ G.t e = v' then X e i j else 0) +
        (if G.t e = v ∧ G.s e = v' then (X e)⁻¹ i j else 0)) := by
  rw [A, En, St, transpose_fromRows, fromCols_mul_fromRows, Matrix.add_apply, kron_transpose_mul_Xh_apply_vendored,
    kron_transpose_mul_Yh_apply_vendored, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Is, It, of_apply]
  split_ifs <;> simp_all




omit [Fintype V] [DecidableEq E] in
theorem incidence_transpose_mul_self_vendored (f : E → V) (v w : V) :
    ((of fun e v => if f e = v then (1 : 𝕜) else 0 : Matrix E V 𝕜)ᵀ *
      (of fun e v => if f e = v then (1 : 𝕜) else 0 : Matrix E V 𝕜)) v w =
      if v = w then ((Finset.univ.filter fun e => f e = v).card : 𝕜) else 0 := by
  rw [mul_apply]
  simp only [transpose_apply, of_apply]
  split_ifs with h
  · subst h
    simp [← ite_and, Finset.sum_boole]
  · refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with h1 h2 <;> simp_all

omit [Fintype V] [DecidableEq E] in
/-- `D` is the diagonal degree matrix. -/
theorem D_eq_vendored : D 𝕜 κ G = diagonal fun iv : κ × V => (deg G iv.2 : 𝕜) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  rw [D, St, transpose_fromRows, fromCols_mul_fromRows, one_kron_transpose_mul_vendored, one_kron_transpose_mul_vendored,
    Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply, Is, It, incidence_transpose_mul_self_vendored,
    incidence_transpose_mul_self_vendored, diagonal_apply, one_apply, deg]
  by_cases hij : i = j
  · subst hij
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [hvw]
  · simp [hij]

/-! ### The reversal -/

variable {X}

theorem Xh_mul_Yh_vendored (hX : ∀ e, IsUnit (X e).det) : Xh X * Yh X = 1 := by
  rw [Xh, Yh, ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext e
  exact mul_nonsing_inv _ (hX e)

theorem Yh_mul_Xh_vendored (hX : ∀ e, IsUnit (X e).det) : Yh X * Xh X = 1 := by
  rw [Xh, Yh, ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext e
  exact nonsing_inv_mul _ (hX e)

/-- `J² = 1`. -/
theorem J_mul_J_vendored (hX : ∀ e, IsUnit (X e).det) : J X * J X = 1 := by
  rw [J, fromBlocks_multiply, Xh_mul_Yh_vendored hX, Yh_mul_Xh_vendored hX]
  simp [fromBlocks_one]

omit [Fintype V] in
/-- `J · En = St`: reversing a directed edge and transporting back lands at its start. -/
theorem J_mul_En_vendored (hX : ∀ e, IsUnit (X e).det) : J X * En G X = St 𝕜 κ G := by
  rw [J, En, St, fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, zero_add, add_zero, ← Matrix.mul_assoc, Xh_mul_Yh_vendored hX, Yh_mul_Xh_vendored hX,
    Matrix.one_mul]

/-- `det(1 − u J) = (1 − u²)^{K·n_E}`. -/
theorem det_one_sub_smul_J_vendored (hX : ∀ e, IsUnit (X e).det) (u : 𝕜) :
    (1 - u • J X).det = (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card E) := by
  have h1 : (1 : Matrix ((κ × E) ⊕ (κ × E)) ((κ × E) ⊕ (κ × E)) 𝕜) - u • J X =
      fromBlocks 1 (-(u • Xh X)) (-(u • Yh X)) 1 := by
    ext (a | a) (b | b) <;> simp [J, one_apply]
  rw [h1, det_fromBlocks_one₁₁, neg_mul_neg, smul_mul_smul_comm, Yh_mul_Xh_vendored hX,
    show (1 : Matrix (κ × E) (κ × E) 𝕜) - (u * u) • 1 = (1 - u ^ 2) • 1 by rw [sub_smul, one_smul, sq],
    det_smul, det_one, mul_one, Fintype.card_prod]

/-- Weinstein–Aronszajn with a nonzero scalar: `det(c − X Y) · c^{|n|} = c^{|m|} · det(c − Y X)`. -/
theorem det_smul_one_sub_mul_comm_vendored {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Xm : Matrix m n 𝕜) (Ym : Matrix n m 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    (c • (1 : Matrix m m 𝕜) - Xm * Ym).det * c ^ Fintype.card n =
      c ^ Fintype.card m * (c • (1 : Matrix n n 𝕜) - Ym * Xm).det := by
  have h1 : c • (1 : Matrix m m 𝕜) - Xm * Ym = c • (1 - (c⁻¹ • Xm) * Ym) := by
    rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 : c • (1 : Matrix n n 𝕜) - Ym * Xm = c • (1 - Ym * (c⁻¹ • Xm)) := by
    rw [smul_sub, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h1, h2, det_smul, det_smul, det_one_sub_mul_comm]
  ring

/-! ### The extended Ihara theorem -/

/-- **Matsuura–Ohta (2.11).** For invertible link matrices and `u² ≠ 1`,
`(1 − u²)^{K·n_V} · det(1 − u W) = (1 − u²)^{K·n_E} · det(1 − u A + u² (D − 1))`.
Proof path: the Ihara side of the Ihara = Kazakov–Migdal identity. -/
theorem extended_ihara_vendored (hX : ∀ e, IsUnit (X e).det) (u : 𝕜) (hu : 1 - u ^ 2 ≠ 0) :
    (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card V) * (1 - u • W G X).det =
      (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card E) *
        (1 - u • A G X + u ^ 2 • (D 𝕜 κ G - 1)).det := by
  have hKK : (u • J X) * (u • J X) = u ^ 2 • (1 : Matrix _ _ 𝕜) := by
    rw [smul_mul_smul_comm, J_mul_J_vendored hX, sq]
  have hPQ : (1 + u • J X) * (1 - u • J X) = (1 - u ^ 2) • (1 : Matrix _ _ 𝕜) := by
    have h : ∀ K : Matrix ((κ × E) ⊕ (κ × E)) ((κ × E) ⊕ (κ × E)) 𝕜, (1 + K) * (1 - K) = 1 - K * K := by
      intro K; noncomm_ring
    rw [h, hKK, sub_smul, one_smul]
  have hW : 1 - u • W G X = (1 + u • J X) - u • (En G X * (St 𝕜 κ G)ᵀ) := by
    rw [W, smul_sub]
    abel
  have hprod : (1 - u • W G X) * (1 - u • J X) =
      (1 - u ^ 2) • 1 - (u • En G X) * ((St 𝕜 κ G)ᵀ * (1 - u • J X)) := by
    rw [hW, Matrix.sub_mul, hPQ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hKE : (u • J X) * En G X = u • St 𝕜 κ G := by
    rw [Matrix.smul_mul, J_mul_En_vendored G hX]
  have hYX : ((St 𝕜 κ G)ᵀ * (1 - u • J X)) * (u • En G X) = u • (A G X - u • D 𝕜 κ G) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc, hKE,
      Matrix.mul_smul]
    rfl
  have hD : (1 - u ^ 2) • (1 : Matrix (κ × V) (κ × V) 𝕜) - u • (A G X - u • D 𝕜 κ G) =
      1 - u • A G X + u ^ 2 • (D 𝕜 κ G - 1) := by
    module
  have key := det_smul_one_sub_mul_comm_vendored (u • En G X) ((St 𝕜 κ G)ᵀ * (1 - u • J X)) hu
  rw [← hprod, det_mul, det_one_sub_smul_J_vendored hX, hYX, hD] at key
  simp only [Fintype.card_sum, Fintype.card_prod, pow_add] at key
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card κ * Fintype.card E) hu)
  linear_combination key

/-- The original Ihara–Bass theorem (`K = 1`, `X = 1`). Proof path: the scalar case of `extended_ihara`. -/
theorem ihara_bass_vendored (u : 𝕜) (hu : 1 - u ^ 2 ≠ 0) :
    (1 - u ^ 2) ^ Fintype.card V * (1 - u • W G (fun _ : E => (1 : Matrix Unit Unit 𝕜))).det =
      (1 - u ^ 2) ^ Fintype.card E *
        (1 - u • A G (fun _ : E => (1 : Matrix Unit Unit 𝕜)) + u ^ 2 • (D 𝕜 Unit G - 1)).det := by
  have h := extended_ihara_vendored G (X := fun _ : E => (1 : Matrix Unit Unit 𝕜)) (fun _ => by simp) u hu
  simpa using h

/-- On a `(q + 1)`-regular graph, `D − 1 = q`, and the Ihara–Bass operator is `1 − u A + q u²`; for `K = 1`,
`X = 1` its eigen-factors are the local Ihara factors `1 − λ u + q u²` (the Hecke pencil `RH.WilsonPencil.pencil` at
`q = 2`). Proof path: the form of `extended_ihara` on the Brandt graphs. -/
theorem extended_ihara_regular_vendored (hX : ∀ e, IsUnit (X e).det) (q : ℕ) (hreg : ∀ v, deg G v = q + 1) (u : 𝕜)
    (hu : 1 - u ^ 2 ≠ 0) :
    (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card V) * (1 - u • W G X).det =
      (1 - u ^ 2) ^ (Fintype.card κ * Fintype.card E) *
        (1 - u • A G X + ((q : 𝕜) * u ^ 2) • (1 : Matrix (κ × V) (κ × V) 𝕜)).det := by
  have hD : u ^ 2 • (D 𝕜 κ G - 1) = ((q : 𝕜) * u ^ 2) • (1 : Matrix (κ × V) (κ × V) 𝕜) := by
    rw [D_eq_vendored]
    ext ⟨i, v⟩ ⟨j, w⟩
    simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply, one_apply, hreg, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [extended_ihara_vendored G hX u hu, hD]

/-! ### The graph Kazakov–Migdal model -/

variable (X)




omit [Fintype V] in
/-- At the tuning, the gKM operator `M − q A` is the Ihara–Bass operator `1 − q A + q² (D − 1)`.
Proof path: identifies the Kazakov–Migdal determinant with the Ihara side. -/
theorem kmMass_sub_vendored (q : 𝕜) :
    kmMass G q - q • A G X = 1 - q • A G X + q ^ 2 • (D 𝕜 κ G - 1) := by
  have hM : kmMass (κ := κ) G q = 1 + q ^ 2 • (D 𝕜 κ G - 1) := by
    rw [D_eq_vendored]
    ext ⟨i, v⟩ ⟨j, w⟩
    simp only [kmMass, diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hM]
  abel

/-- **Ihara = Kazakov–Migdal.** At the tuning (3.9), the determinant left by integrating out the gKM scalars is the
extended Ihara determinant: `(1 − q²)^{K·n_E} det(M − q A_X) = (1 − q²)^{K·n_V} det(1 − q W_X)`, so
`det(M − q A_X)^{−1/2} = (1 − q²)^{K (n_E − n_V)/2} ζ_G(q; X)^{1/2}` (Matsuura–Ohta (3.12)).
Proof path: the bridge from the lattice gauge model to the Ihara zeta function. -/
theorem gKM_det_eq_ihara_vendored (hX : ∀ e, IsUnit (X e).det) (q : 𝕜) (hq : 1 - q ^ 2 ≠ 0) :
    (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card E) * (kmMass G q - q • A G X).det =
      (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card V) * (1 - q • W G X).det := by
  rw [kmMass_sub_vendored, extended_ihara_vendored G hX q hq]

/-- The same in terms of `ζ_G(q; X)`: `det(M − q A_X) · ζ_G(q; X) = (1 − q²)^{K·n_V} / (1 − q²)^{K·n_E}` when
`det(1 − q W_X) ≠ 0`. Proof path: the zeta form of the bridge. -/
theorem gKM_det_mul_zeta_vendored (hX : ∀ e, IsUnit (X e).det) (q : 𝕜) (hq : 1 - q ^ 2 ≠ 0)
    (hW : (1 - q • W G X).det ≠ 0) :
    (kmMass G q - q • A G X).det * zeta G X q =
      (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card V) / (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card E) := by
  have h := gKM_det_eq_ihara_vendored G X hX q hq
  have hE : (1 - q ^ 2) ^ (Fintype.card κ * Fintype.card E) ≠ 0 := pow_ne_zero _ hq
  rw [zeta, eq_div_iff hE]
  field_simp
  linear_combination h




theorem linkAd_isUnit_vendored {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    IsUnit (linkAd U).det := by
  refine isUnit_det_of_right_inverse (B := star U ⊗ₖ U) ?_
  rw [linkAd, ← mul_kronecker_mul, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU, one_kronecker_one]

/-- **The graph Kazakov–Migdal model with unitary links.** For `U e ∈ U(N)` and the tuning (3.9), the determinant of
the scalar operator with links `U e ⊗ U e†` is the extended Ihara determinant:
`(1 − q²)^{N²·n_E} det(M − q A_U) = (1 − q²)^{N²·n_V} det(1 − q W_U)`.
Proof path: Matsuura–Ohta's identity of the gKM partition function's integrand with `ζ_G(q; U)^{1/2}`. -/
theorem gKM_unitary_vendored {N : ℕ} (U : E → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ e, U e ∈ unitaryGroup (Fin N) ℂ)
    (q : ℂ) (hq : 1 - q ^ 2 ≠ 0) :
    (1 - q ^ 2) ^ (N ^ 2 * Fintype.card E) * (kmMass G q - q • A G (fun e => linkAd (U e))).det =
      (1 - q ^ 2) ^ (N ^ 2 * Fintype.card V) * (1 - q • W G (fun e => linkAd (U e))).det := by
  have h := gKM_det_eq_ihara_vendored G (fun e => linkAd (U e)) (fun e => linkAd_isUnit_vendored (hU e)) q hq
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using h

end RH.IharaKM

#print axioms RH.IharaKM.W_ff_vendored
#print axioms RH.IharaKM.W_fb_vendored
#print axioms RH.IharaKM.W_bf_vendored
#print axioms RH.IharaKM.W_bb_vendored
#print axioms RH.IharaKM.A_apply_vendored
#print axioms RH.IharaKM.D_eq_vendored
#print axioms RH.IharaKM.J_mul_J_vendored
#print axioms RH.IharaKM.J_mul_En_vendored
#print axioms RH.IharaKM.det_one_sub_smul_J_vendored
#print axioms RH.IharaKM.extended_ihara_vendored
#print axioms RH.IharaKM.ihara_bass_vendored
#print axioms RH.IharaKM.extended_ihara_regular_vendored
#print axioms RH.IharaKM.kmMass_sub_vendored
#print axioms RH.IharaKM.gKM_det_eq_ihara_vendored
#print axioms RH.IharaKM.gKM_det_mul_zeta_vendored
#print axioms RH.IharaKM.gKM_unitary_vendored
