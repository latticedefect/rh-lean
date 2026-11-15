import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import IharaKM

/-!
# The cycle expansion: the Ihara zeta function as a sum of Wilson loops

Matsuura–Ohta, *Kazakov–Migdal model on the graph and Ihara zeta function* (arXiv:2204.06424), (2.10): with an
invertible matrix `X e` on every edge, `ζ_G(u; X) = exp Σ_k (u^k / k) Σ_{C reduced, |C| = k} Tr P_C(X)`, the sum over the
closed reduced paths `C` of length `k` and `P_C(X)` the ordered product of the transports along `C` (a Wilson loop).
`IharaKM.lean` has `ζ_G(u; X) = det(1 − u W)⁻¹` and the determinant identities; this file adds the loops.

* `trace_W_pow`: `Tr(W^k)` is the sum of the Wilson loops over the closed reduced paths of length `k` (`loopSum`).
* `cycle_expansion`: the expansion in its logarithmic-derivative form, `−(d/du) det(1 − uW) = det(1 − uW) · Σ_k N_k u^{k−1}`
  with `N_k = loopSum`, as a congruence of polynomials modulo `u^N` for every `N` (so in every characteristic);
  `cycle_expansion_coeff` is the same identity coefficient by coefficient (Newton's identities).
* General statements used: the trace of an ordered product of matrices as a sum over closed chains of indices
  (`trace_prod_ofFn`, `trace_pow_succ`), Jacobi's formula for a matrix of polynomials (`derivative_det`), and the
  logarithmic derivative of `det(1 − X W)` (`charpolyRev_logDeriv`, `charpolyRev_newton`).

The exponential form itself (a power series in characteristic zero) is not stated.
-/

set_option autoImplicit false
noncomputable section

namespace RH.IharaKM

open Matrix Finset Polynomial

section General

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry of an ordered product `A 0 * A 1 * ⋯ * A n` of matrices is the sum, over the chains `c` of indices from the
row index to the column index, of the products of the entries `A i (c i) (c (i+1))`. It gives `trace_prod_ofFn`. -/
theorem prod_ofFn_apply (n : ℕ) (A : Fin (n + 1) → Matrix ι ι R) (a b : ι) :
    (List.ofFn A).prod a b =
      ∑ c : Fin (n + 2) → ι, if c 0 = a ∧ c (Fin.last (n + 1)) = b then
        ∏ i : Fin (n + 1), A i (c i.castSucc) (c i.succ) else 0 := by
  induction n generalizing a with
  | zero =>
    rw [Fintype.sum_eq_single (![a, b] : Fin 2 → ι)]
    · simp
    · intro c hc
      rw [if_neg]
      rintro ⟨h0, h1⟩
      apply hc
      funext i
      fin_cases i <;> simp_all
  | succ n ih =>
    have key : ∀ (L : ι → (Fin (n + 2) → ι) → R),
        (∑ c : Fin (n + 3) → ι, if c 0 = a ∧ c (Fin.last (n + 2)) = b then
          L (c 0) (fun i => c i.succ) else 0) =
        ∑ c' : Fin (n + 2) → ι, if c' (Fin.last (n + 1)) = b then L a c' else 0 := by
      intro L
      rw [← (Fin.consEquiv fun _ : Fin (n + 3) => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [Fin.consEquiv, ← Fin.succ_last]
      · intro x _ hx
        simp [Fin.consEquiv, hx]
      · simp
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih]
    have rhs := key (fun x c' => A 0 x (c' 0) * ∏ i : Fin (n + 1), A i.succ (c' i.castSucc) (c' i.succ))
    have lhs : (∑ m, A 0 a m * ∑ c' : Fin (n + 2) → ι, if c' 0 = m ∧ c' (Fin.last (n + 1)) = b then
        ∏ i : Fin (n + 1), A i.succ (c' i.castSucc) (c' i.succ) else 0) =
        ∑ c' : Fin (n + 2) → ι, if c' (Fin.last (n + 1)) = b then
          A 0 a (c' 0) * ∏ i : Fin (n + 1), A i.succ (c' i.castSucc) (c' i.succ) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_eq_single (c' 0)]
      · simp
      · intro m _ hm
        simp [Ne.symm hm]
      · simp
    rw [lhs, ← rhs]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c 0 = a ∧ c (Fin.last (n + 2)) = b
    · rw [if_pos h, if_pos h]
      symm
      rw [Fin.prod_univ_succ]
      simp
    · rw [if_neg h, if_neg h]

/-- On a chain closed up by its first entry, the entry after `i` is the entry at the cyclic successor `i + 1`. -/
theorem snoc_succ_cyclic {α : Type*} (n : ℕ) (c : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (Fin.snoc c (c 0) : Fin (n + 2) → α) i.succ = c (i + 1) := by
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
  | cast j => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]

/-- The first entry of a chain is unchanged by appending an entry. -/
theorem snoc_zero' {α : Type*} (n : ℕ) (c : Fin (n + 1) → α) (x : α) :
    (Fin.snoc c x : Fin (n + 2) → α) 0 = c 0 := by
  simp

/-- The trace of an ordered product `A 0 * ⋯ * A n` of matrices is the sum over the closed chains `c` of indices of the
products `∏ i, A i (c i) (c (i+1))`, the successor taken cyclically. Used twice in `trace_W_pow`: for the powers of the
edge matrix and for the trace of a Wilson loop. -/
theorem trace_prod_ofFn (n : ℕ) (A : Fin (n + 1) → Matrix ι ι R) :
    trace (List.ofFn A).prod = ∑ c : Fin (n + 1) → ι, ∏ i : Fin (n + 1), A i (c i) (c (i + 1)) := by
  simp_rw [trace, diag_apply, prod_ofFn_apply]
  rw [Finset.sum_comm]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (c 0)]
  · rw [Finset.sum_eq_single (c 0)]
    · simp only [Fin.snocEquiv, Equiv.coe_fn_mk, snoc_zero', Fin.snoc_last, and_self, if_true]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.snoc_castSucc, snoc_succ_cyclic]
    · intro a _ ha
      simp [Fin.snocEquiv, Ne.symm ha]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro a _
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, snoc_zero', Fin.snoc_last]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hx (h2.trans h1.symm)
  · simp

/-- The trace of the power `M ^ (n+1)` is the sum over the closed walks `g` of length `n + 1` of the products of the
entries `M (g i) (g (i+1))`. -/
theorem trace_pow_succ (M : Matrix ι ι R) (n : ℕ) :
    trace (M ^ (n + 1)) = ∑ g : Fin (n + 1) → ι, ∏ i : Fin (n + 1), M (g i) (g (i + 1)) := by
  have h := trace_prod_ofFn n (fun _ => M)
  rwa [List.ofFn_const, List.prod_replicate] at h

/-- Jacobi's formula for a matrix of polynomials: the derivative of the determinant is the trace of the adjugate times
the entrywise derivative. It gives the derivative of `det(1 − X W)` in `derivative_charpolyRev`. -/
theorem derivative_det (M : Matrix ι ι R[X]) :
    derivative M.det = trace (adjugate M * M.map (derivative : R[X] → R[X])) := by
  have hcol : ∀ j, (M.updateCol j fun k => derivative (M k j)).det =
      ∑ k, adjugate M j k * derivative (M k j) := by
    intro j
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [det_apply']
  simp only [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add]
  simp_rw [Polynomial.derivative_prod_finset]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hcol j, det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]

omit [Fintype ι] in
/-- The entrywise derivative of `1 − X W` is `−W`. -/
theorem map_derivative_one_sub (W : Matrix ι ι R) :
    (1 - (X : R[X]) • W.map C).map (derivative : R[X] → R[X]) = -(W.map C) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The derivative of `det(1 − X W)` is `−Tr(adj(1 − X W) W)`. -/
theorem derivative_charpolyRev (W : Matrix ι ι R) :
    derivative W.charpolyRev = -trace (adjugate (1 - (X : R[X]) • W.map C) * W.map C) := by
  rw [Matrix.charpolyRev, derivative_det, map_derivative_one_sub, Matrix.mul_neg, Matrix.trace_neg]

/-- The trace of a power of a constant matrix, taken over the polynomials, is the constant polynomial of the trace. -/
theorem trace_map_C_pow (W : Matrix ι ι R) (k : ℕ) : trace ((W.map C) ^ k) = C (trace (W ^ k)) := by
  have h : (W.map C) ^ k = (W ^ k).map (C : R → R[X]) := by
    have := map_pow (C : R →+* R[X]).mapMatrix W k
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [h]
  simp [trace, map_sum]

/-- The logarithmic derivative of `det(1 − X W)`, truncated at any order `N`:
`(det(1 − XW))′ + det(1 − XW) · Σ_{j < N} Tr(W^{j+1}) X^j` is `X^N` times a polynomial. So
`−(det(1 − XW))′ / det(1 − XW) = Σ_j Tr(W^{j+1}) X^j` as power series, over any commutative ring. -/
theorem charpolyRev_logDeriv (W : Matrix ι ι R) (N : ℕ) :
    derivative W.charpolyRev + W.charpolyRev * ∑ j ∈ range N, C (trace (W ^ (j + 1))) * X ^ j =
      X ^ N * -trace (adjugate (1 - (X : R[X]) • W.map C) * (W.map C) ^ (N + 1)) := by
  set M : Matrix ι ι R[X] := 1 - (X : R[X]) • W.map C with hM
  set W' : Matrix ι ι R[X] := W.map C with hW'
  have geo : M * ∑ j ∈ range N, ((X : R[X]) • W') ^ j = 1 - ((X : R[X]) • W') ^ N := mul_neg_geom_sum _ _
  have h1 : adjugate M * (1 - ((X : R[X]) • W') ^ N) = M.det • ∑ j ∈ range N, ((X : R[X]) • W') ^ j := by
    rw [← geo, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  have h2 : trace (adjugate M * (1 - ((X : R[X]) • W') ^ N) * W') =
      trace ((M.det • ∑ j ∈ range N, ((X : R[X]) • W') ^ j) * W') := by rw [h1]
  have hL : trace (adjugate M * (1 - ((X : R[X]) • W') ^ N) * W') =
      -derivative W.charpolyRev - X ^ N * trace (adjugate M * W' ^ (N + 1)) := by
    rw [derivative_charpolyRev, neg_neg, mul_sub, mul_one, sub_mul, trace_sub, _root_.smul_pow,
      Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc, ← pow_succ]
  have hR : trace ((M.det • ∑ j ∈ range N, ((X : R[X]) • W') ^ j) * W') =
      W.charpolyRev * ∑ j ∈ range N, C (trace (W ^ (j + 1))) * X ^ j := by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Finset.sum_mul, trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_pow, Matrix.smul_mul, trace_smul, smul_eq_mul, ← pow_succ, trace_map_C_pow, mul_comm]
  rw [hL, hR] at h2
  linear_combination -h2

/-- Newton's identities for a matrix: with `c_m` the coefficients of `det(1 − X W)`,
`(n + 1) c_{n+1} + Σ_{i + j = n} c_i Tr(W^{j+1}) = 0`. The coefficientwise form of `charpolyRev_logDeriv`. -/
theorem charpolyRev_newton (W : Matrix ι ι R) (n : ℕ) :
    W.charpolyRev.coeff (n + 1) * ((n : R) + 1) +
      ∑ p ∈ antidiagonal n, W.charpolyRev.coeff p.1 * trace (W ^ (p.2 + 1)) = 0 := by
  have h := congrArg (fun p : R[X] => p.coeff n) (charpolyRev_logDeriv W (n + 1))
  have hr : ((X : R[X]) ^ (n + 1) *
      -trace (adjugate (1 - (X : R[X]) • W.map C) * (W.map C) ^ (n + 1 + 1))).coeff n = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  beta_reduce at h
  rw [hr, coeff_add, coeff_derivative, coeff_mul] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : p.2 < n + 1 := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  congr 1
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hn
    exact absurd (Finset.mem_range.mpr hp2) hn

end General

section Loops

variable {𝕜 : Type*} [Field 𝕜]
variable {V E κ : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
variable (G : Graph V E) (X : E → Matrix κ κ 𝕜)

/-- Where a directed edge starts: `inl e` is the edge `e` run forward, `inr e` is `e` run backward. -/
def src : E ⊕ E → V
  | .inl e => G.s e
  | .inr e => G.t e

/-- Where a directed edge ends. -/
def tgt : E ⊕ E → V
  | .inl e => G.t e
  | .inr e => G.s e

/-- The transport along a directed edge: `X e` forward, `(X e)⁻¹` backward. -/
def link : E ⊕ E → Matrix κ κ 𝕜
  | .inl e => X e
  | .inr e => (X e)⁻¹

/-- `d'` may follow `d` on a reduced path: it starts where `d` ends and is not `d` run backward. -/
def Follows (d d' : E ⊕ E) : Prop := tgt G d = src G d' ∧ d' ≠ d.swap

instance (d d' : E ⊕ E) : Decidable (Follows G d d') := by
  unfold Follows
  infer_instance

/-- The edge matrix `W` in terms of directed edges: its block from `d` to `d'` is the transport along `d` when `d'` may
follow `d`, and zero otherwise (`W_ff`, `W_fb`, `W_bf`, `W_bb` in one statement). -/
theorem W_apply (i j : κ) (d d' : E ⊕ E) :
    W G X (Equiv.prodSumDistrib κ E E (i, d)) (Equiv.prodSumDistrib κ E E (j, d')) =
      if Follows G d d' then link X d i j else 0 := by
  rcases d with e | e <;> rcases d' with e' | e'
  · simp [W_ff, Follows, src, tgt, link]
  · simp [W_fb, Follows, src, tgt, link]
  · simp [W_bf, Follows, src, tgt, link]
  · simp [W_bb, Follows, src, tgt, link]

/-- A closed reduced path of length `n + 1`: every directed edge is followed by the next, the last by the first. -/
def Reduced {n : ℕ} (f : Fin (n + 1) → E ⊕ E) : Prop := ∀ i, Follows G (f i) (f (i + 1))

instance {n : ℕ} (f : Fin (n + 1) → E ⊕ E) : Decidable (Reduced G f) := by
  unfold Reduced
  infer_instance

/-- The Wilson loop of a path: the ordered product of the transports along it. -/
def hol {n : ℕ} (f : Fin n → E ⊕ E) : Matrix κ κ 𝕜 := (List.ofFn fun i => link X (f i)).prod

/-- The sum of the traces of the Wilson loops over the closed reduced paths of length `n + 1`. -/
def loopSum (n : ℕ) : 𝕜 := ∑ f : Fin (n + 1) → E ⊕ E, if Reduced G f then trace (hol X f) else 0

/-- **Wilson loops.** `Tr(W^k)` is the sum, over the closed reduced paths of length `k`, of the traces of their Wilson
loops. This is the statement that joins the determinant side of `IharaKM` (`extended_ihara`, `gKM_det_eq_ihara`) to
loops on the graph. -/
theorem trace_W_pow (n : ℕ) : trace (W G X ^ (n + 1)) = loopSum G X n := by
  rw [trace_pow_succ]
  let Φ : ((Fin (n + 1) → E ⊕ E) × (Fin (n + 1) → κ)) ≃ (Fin (n + 1) → (κ × E) ⊕ (κ × E)) :=
    { toFun := fun p i => Equiv.prodSumDistrib κ E E (p.2 i, p.1 i)
      invFun := fun g => (fun i => ((Equiv.prodSumDistrib κ E E).symm (g i)).2,
        fun i => ((Equiv.prodSumDistrib κ E E).symm (g i)).1)
      left_inv := fun p => by simp
      right_inv := fun g => by funext i; simp }
  rw [← Φ.sum_comp, Fintype.sum_prod_type]
  unfold loopSum
  refine Finset.sum_congr rfl fun f _ => ?_
  have hc : ∀ c : Fin (n + 1) → κ, ∏ i, W G X (Φ (f, c) i) (Φ (f, c) (i + 1)) =
      if Reduced G f then ∏ i, link X (f i) (c i) (c (i + 1)) else 0 := by
    intro c
    simp only [Φ, Equiv.coe_fn_mk, W_apply]
    rw [Finset.prod_ite_zero]
    simp [Reduced]
  simp_rw [hc]
  split_ifs with h
  · rw [hol, trace_prod_ofFn]
  · simp

/-- The polynomial `det(1 − X W)` evaluates to `det(1 − u W)`, the reciprocal of the extended Ihara zeta function. -/
theorem eval_charpolyRev_W (u : 𝕜) : (W G X).charpolyRev.eval u = (1 - u • W G X).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a b
  by_cases h : a = b <;> simp [h] <;> exact mul_comm _ _

/-- The extended Ihara zeta function is the reciprocal of the value of `det(1 − X W)`. -/
theorem zeta_eq_inv_eval (u : 𝕜) : zeta G X u = ((W G X).charpolyRev.eval u)⁻¹ := by
  rw [zeta, eval_charpolyRev_W]

/-- **The cycle expansion** (Matsuura–Ohta (2.10)), in its logarithmic-derivative form: with `P = det(1 − X W) = ζ⁻¹`
and `N_k` the sum of the Wilson loops over the closed reduced paths of length `k`, `P′ + P · Σ_{k ≤ N} N_k X^{k−1}` is
divisible by `X^N` for every `N`; that is, `u ζ′/ζ = Σ_k N_k u^k` as power series. -/
theorem cycle_expansion (N : ℕ) :
    ∃ Q : 𝕜[X], derivative (W G X).charpolyRev +
      (W G X).charpolyRev * ∑ j ∈ range N, C (loopSum G X j) * (Polynomial.X : 𝕜[X]) ^ j =
        (Polynomial.X : 𝕜[X]) ^ N * Q := by
  refine ⟨-trace (adjugate (1 - (Polynomial.X : 𝕜[X]) • (W G X).map C) * ((W G X).map C) ^ (N + 1)), ?_⟩
  simp_rw [← trace_W_pow]
  exact charpolyRev_logDeriv _ N

/-- The cycle expansion coefficient by coefficient: with `c_m` the coefficients of `ζ⁻¹ = det(1 − X W)` and `N_k` the
Wilson-loop sums, `(n + 1) c_{n+1} + Σ_{i + j = n} c_i N_{j+1} = 0`. -/
theorem cycle_expansion_coeff (n : ℕ) :
    (W G X).charpolyRev.coeff (n + 1) * ((n : 𝕜) + 1) +
      ∑ p ∈ antidiagonal n, (W G X).charpolyRev.coeff p.1 * loopSum G X p.2 = 0 := by
  simp_rw [← trace_W_pow]
  exact charpolyRev_newton _ n

end Loops

end RH.IharaKM

#print axioms RH.IharaKM.trace_prod_ofFn
#print axioms RH.IharaKM.derivative_det
#print axioms RH.IharaKM.charpolyRev_logDeriv
#print axioms RH.IharaKM.charpolyRev_newton
#print axioms RH.IharaKM.W_apply
#print axioms RH.IharaKM.trace_W_pow
#print axioms RH.IharaKM.zeta_eq_inv_eval
#print axioms RH.IharaKM.cycle_expansion
#print axioms RH.IharaKM.cycle_expansion_coeff
