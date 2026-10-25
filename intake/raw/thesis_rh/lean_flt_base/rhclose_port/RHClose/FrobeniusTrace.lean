import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import RHClose.HeckeLOperator

/-!
# `FrobeniusTrace` — the operator exponentiates the trace of Frobenius (skeleton, 2026-09-05)

Tom (2026-09-04): "`e^{−iB₂t}` exponentiates the *trace* of Frobenius." `HeckeLOperator` put the tower and its
Ihara pencil `1 − T_p X + p X²` in the kernel; this file puts the Frobenius itself there and proves the sentence.

* **The Frobenius companion** `F_p = [[T_p, −p],[1, 0]]`, a `2×2` block matrix over the Hecke ring. Its
  characteristic relation is the pencil: `F_p² = T_p F_p − p`. Its eigenvalues (on each Hecke eigenline) are the
  Frobenius roots `α, ᾱ` with `α + ᾱ = a_p`, `αᾱ = p`.
* **The Frobenius power sums** `Tr(F_p^k) = α^k + ᾱ^k`, as matrices: `frobTrace S p k := dickson 1 p k (T_p)`
  — Mathlib's first-kind Dickson polynomial evaluated at `T_p` (`Polynomial.dickson`, `dickson_add_two`).
  The tower itself is the second-kind Dickson polynomial: `T_{p^k} = dickson 2 p k (T_p)`.
* **The Newton identity** `(Σ_{k≥1} Tr(F_p^k) X^k)·(1 − T_p X + p X²) = T_p X − 2p X²`: the generating function
  of Frobenius traces is `−X·pencil'/pencil`, the logarithmic derivative of the local Euler factor — stated as a
  finite algebraic identity in `PowerSeries (Matrix …)`, no logs, no inverses, no analysis. Equivalently
  `Σ_k Tr(F_p^k) X^k = (T_p X − 2p X²)·Σ_k T_{p^k} X^k`. This is the local half of the explicit formula in tower
  coordinates: the prime side of Weil's formula is `Σ_p Σ_k Tr(F_p^k)·log p·g(k log p)`.
* **The photon**: `Tr(F_p^k) 𝟙 = (1 + p^k) 𝟙` — the photon Frobenius is `diag(1, p)` (`H⁰ ⊕ H²` of `ℙ¹`), whose
  `1` is ζ(s)'s prime side and whose `p^k` is ζ(s−1)'s. Its companion `[[p+1, −p],[1, 0]]` has characteristic
  polynomial `(X − 1)(X − p)`.
* **At 167**: `Tr(F_2²) = T_4 − 2 = T_2² − 4` on the tree's literals.

Nothing here touches ζ's zeros; it is the exact kernel form of what the operator's Euler product *is*.

Rebuild rule: searched (2026-09-05) `dickson`/`Dickson`/`Newton`/`companion`/`Frobenius`/`power sum` — SpherePacking
0/0/0/2 (Kesten–McKay-style prose)/0/0; ClassicalRH: `companion` = Kesten–McKay's companion family and
`Confluence/LucasSpine.lean`'s companion of `x²+x−1` (orbit-a, scalar), `ChebyshevIhara.lean` (scalar recursion);
RiemannHypothesis, PNT: none on the Hecke tower. Mathlib stood on: `Polynomial.dickson`, `dickson_zero`,
`dickson_one`, `dickson_two`, `dickson_add_two`, `Polynomial.aeval_*`, `Matrix.trace_*`, `Matrix.charpoly_fin_two`,
`PowerSeries.coeff_mul_X_pow'`, `PowerSeries.coeff_mul_C` (as in `HeckeLOperator.localSeries_mul_pencil`).
-/

namespace RHClose.FrobeniusTrace

open Matrix Polynomial RHClose.HeckeLOperator

variable {H N : ℕ}

/-! ## §1 The Frobenius companion and its power sums -/

/-- **The Frobenius companion at `p`**: `F_p = [[T_p, −p·1],[1, 0]]`, a `2×2` block matrix over the Hecke ring. -/
noncomputable def frobenius (S : HeckeTower H N) (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin H) (Fin H) ℤ) :=
  !![S.T p, -((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ)); (1 : Matrix (Fin H) (Fin H) ℤ), 0]

/-- **The `k`-th Frobenius power sum** `α^k + ᾱ^k`, as a matrix: the first-kind Dickson polynomial
`dickson 1 p k` evaluated at `T_p`. -/
noncomputable def frobTrace (S : HeckeTower H N) (p : ℕ) (k : ℕ) : Matrix (Fin H) (Fin H) ℤ :=
  aeval (S.T p) (dickson 1 (p : ℤ) k)

theorem frobTrace_zero (S : HeckeTower H N) (p : ℕ) :
    frobTrace S p 0 = (2 : Matrix (Fin H) (Fin H) ℤ) := by
  unfold frobTrace
  simp only [dickson_zero, map_ofNat, map_sub]
  norm_num

theorem frobTrace_one (S : HeckeTower H N) (p : ℕ) : frobTrace S p 1 = S.T p := by
  simp [frobTrace, dickson_one]

/-- The Frobenius power sums obey the Ihara recursion with initial data `(2, T_p)` (Newton). -/
theorem frobTrace_add_two (S : HeckeTower H N) (p k : ℕ) :
    frobTrace S p (k + 2) = S.T p * frobTrace S p (k + 1) - (p : ℤ) • frobTrace S p k := by
  unfold frobTrace
  rw [dickson_add_two]
  simp

/-- **The tower is the second-kind Dickson polynomial in `T_p`**: `T_{p^k} = dickson 2 p k (T_p)` at good `p`. -/
theorem T_prime_pow_eq_dickson (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∀ k, S.T (p ^ k) = aeval (S.T p) (dickson 2 (p : ℤ) k) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [S.T_one, dickson_zero, map_ofNat, map_sub]; norm_num
  | one => simp [dickson_one]
  | more n ih1 ih2 =>
      rw [S.recursion p n hp hN, dickson_add_two]
      simp only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      rw [ih1, ih2]

/-- **Dickson identity**: the `n+2`-th first-kind Dickson polynomial is the `n+2`-th second-kind Dickson
polynomial minus `a` times the `n`-th second-kind Dickson polynomial, by two-step induction from
`dickson_add_two`. -/
private theorem dickson_one_eq_two_sub (a : ℤ) :
    ∀ n : ℕ, dickson 1 a (n + 2) = dickson 2 a (n + 2) - C a * dickson 2 a n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [dickson_zero]; ring
  | one =>
      simp [dickson_add_two, dickson_one, dickson_zero]; ring
  | more n ih1 ih2 =>
      have e1 : dickson 1 a (n + 2 + 2) = X * dickson 1 a (n + 2 + 1) - C a * dickson 1 a (n + 2) :=
        dickson_add_two 1 a (n + 2)
      have e2 : dickson 2 a (n + 2 + 2) = X * dickson 2 a (n + 2 + 1) - C a * dickson 2 a (n + 2) :=
        dickson_add_two 2 a (n + 2)
      have e3 : dickson 2 a (n + 2) = X * dickson 2 a (n + 1) - C a * dickson 2 a n :=
        dickson_add_two 2 a n
      have hn2 : n + 2 + 1 = n + 1 + 2 := by ring
      rw [hn2] at e1 e2
      rw [e1, e2, ih2, ih1, e3]
      ring

/-- **Closed form**: `α^{k+2} + ᾱ^{k+2} = T_{p^{k+2}} − p·T_{p^k}` (first kind = second kind minus `p` times the
second kind two steps down). -/
theorem frobTrace_eq_T_sub (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (k : ℕ) :
    frobTrace S p (k + 2) = S.T (p ^ (k + 2)) - (p : ℤ) • S.T (p ^ k) := by
  unfold frobTrace
  rw [dickson_one_eq_two_sub, map_sub, map_mul,
      ← T_prime_pow_eq_dickson S p hp hN (k + 2), ← T_prime_pow_eq_dickson S p hp hN k, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-! ## §2 The trace of Frobenius -/

/-- The companion satisfies its own pencil: `F_p² = T_p·F_p − p·1` (with `T_p` acting as the scalar block). -/
theorem frobenius_sq (S : HeckeTower H N) (p : ℕ) :
    frobenius S p ^ 2 = Matrix.scalar (Fin 2) (S.T p) * frobenius S p
      - (p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) (Matrix (Fin H) (Fin H) ℤ)) := by
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, pow_two]
  unfold frobenius
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [smul_eq_mul, Matrix.sub_apply, Matrix.natCast_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val'] <;> ring

/-- **The trace of Frobenius**: `Tr(F_p^k) = α^k + ᾱ^k` — the block trace of the `k`-th power of the companion,
valued in the Hecke ring, is the `k`-th Frobenius power sum. -/
theorem trace_frobenius_pow (S : HeckeTower H N) (p : ℕ) (k : ℕ) :
    (frobenius S p ^ k).trace = frobTrace S p k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Matrix.trace_one, Fintype.card_fin, frobTrace_zero]
  | one => simp [pow_one, Matrix.trace_fin_two, frobenius, frobTrace_one]
  | more n ih1 ih2 =>
      have hbase : Matrix.scalar (Fin 2) (S.T p) * frobenius S p
          = frobenius S p * Matrix.scalar (Fin 2) (S.T p) := by
        unfold frobenius
        ext i j : 2
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            Matrix.natCast_apply, Matrix.one_apply,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.empty_val'] <;> ring
      have hcomm : Matrix.scalar (Fin 2) (S.T p) * frobenius S p ^ n
          = frobenius S p ^ n * Matrix.scalar (Fin 2) (S.T p) :=
        Commute.pow_right hbase n
      rw [pow_add, frobenius_sq, mul_sub, Matrix.trace_sub]
      have e1 : frobenius S p ^ n * (Matrix.scalar (Fin 2) (S.T p) * frobenius S p)
          = Matrix.scalar (Fin 2) (S.T p) * frobenius S p ^ (n + 1) := by
        rw [← mul_assoc, ← hcomm, mul_assoc, ← pow_succ]
      have e2 : Matrix.scalar (Fin 2) (S.T p) * frobenius S p ^ (n + 1)
          = S.T p • frobenius S p ^ (n + 1) := by
        rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
      have e3 : frobenius S p ^ n *
          ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) (Matrix (Fin H) (Fin H) ℤ)))
          = (p : ℤ) • frobenius S p ^ n := by
        rw [mul_smul_comm, mul_one]
      have e4 : (S.T p • frobenius S p ^ (n + 1)).trace = S.T p * (frobenius S p ^ (n + 1)).trace := by
        rw [Matrix.trace_smul, smul_eq_mul]
      have e5 : ((p : ℤ) • frobenius S p ^ n).trace = (p : ℤ) • (frobenius S p ^ n).trace := by
        rw [Matrix.trace_smul]
      rw [e1, e2, e3, e4, e5, ih1, ih2]
      exact (frobTrace_add_two S p n).symm

/-! ## §3 The Newton identity with the Ihara pencil -/

/-- The generating function of Frobenius traces, `Σ_{k≥1} Tr(F_p^k) X^k`. -/
noncomputable def frobSeries (S : HeckeTower H N) (p : ℕ) : PowerSeries (Matrix (Fin H) (Fin H) ℤ) :=
  PowerSeries.mk fun k => if k = 0 then 0 else frobTrace S p k

/-- `T_p` commutes with every Frobenius power sum `Tr(F_p^j)` (each is a polynomial in `T_p`), by two-step
induction through `frobTrace_add_two`. -/
private theorem frobTrace_comm_T (S : HeckeTower H N) (p j : ℕ) :
    S.T p * frobTrace S p j = frobTrace S p j * S.T p := by
  induction j using Nat.twoStepInduction with
  | zero => rw [frobTrace_zero, mul_two, two_mul]
  | one => rw [frobTrace_one]
  | more n ih1 ih2 =>
      rw [frobTrace_add_two, mul_sub, sub_mul]
      congr 1
      · rw [ih2, ← mul_assoc, ih2]
      · rw [mul_smul_comm, ih1, ← smul_mul_assoc]

/-- **Newton's identity**: `(Σ_{k≥1} Tr(F_p^k) X^k)·(1 − T_p X + p X²) = T_p X − 2p X²` — i.e. the Frobenius
trace series is `−X·pencil'/pencil`, the logarithmic derivative of the local Euler factor, as a finite algebraic
identity. No tower law is used: this is the Dickson recursion alone. -/
theorem frobSeries_mul_pencil (S : HeckeTower H N) (p : ℕ) :
    frobSeries S p * pencil S p
      = PowerSeries.C (S.T p) * PowerSeries.X
        - PowerSeries.C (((2 : ℤ) * p) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2 := by
  have key : frobSeries S p * pencil S p
      = frobSeries S p - (frobSeries S p * PowerSeries.C (S.T p)) * PowerSeries.X ^ 1
        + (frobSeries S p * PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) *
          PowerSeries.X ^ 2 := by
    unfold pencil
    noncomm_ring
  rw [key]
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub,
      PowerSeries.coeff_mul_X_pow' (frobSeries S p * PowerSeries.C (S.T p)) 1 n,
      PowerSeries.coeff_mul_X_pow' (frobSeries S p *
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) 2 n,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C, map_sub]
  simp only [frobSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  match n with
  | 0 => simp
  | 1 => simp [frobTrace_one]
  | 2 =>
      simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl]
      rw [if_neg (show ¬ (2 : ℕ) = 0 by omega), if_pos (show (1 : ℕ) ≤ 2 by omega),
          if_neg (show ¬ (1 : ℕ) = 0 by omega), if_pos (show (2 : ℕ) ≤ 2 by omega)]
      simp only [if_true]
      rw [if_neg (show ¬ (2 : ℕ) = 1 by omega), zero_mul, add_zero,
          frobTrace_add_two S p 0, frobTrace_one, frobTrace_zero]
      have h2 : (2 : Matrix (Fin H) (Fin H) ℤ) = 1 + 1 := by norm_num
      rw [h2, smul_add, ← add_smul, ← two_mul]
      abel
  | m + 3 =>
      have e1 : m + 3 - 1 = m + 2 := by omega
      have e2 : m + 3 - 2 = m + 1 := by omega
      rw [e1, e2, if_neg (show ¬ (m + 3 = 0) by omega), if_pos (show (1 : ℕ) ≤ m + 3 by omega),
          if_neg (show ¬ (m + 2 = 0) by omega), if_pos (show (2 : ℕ) ≤ m + 3 by omega),
          if_neg (show ¬ (m + 1 = 0) by omega), if_neg (show ¬ (m + 3 = 1) by omega),
          if_neg (show ¬ (m + 3 = 2) by omega)]
      have hrec : frobTrace S p (m + 3) = S.T p * frobTrace S p (m + 2) - (p : ℤ) • frobTrace S p (m + 1) :=
        frobTrace_add_two S p (m + 1)
      have hsmul : frobTrace S p (m + 1) * ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))
          = (p : ℤ) • frobTrace S p (m + 1) := by
        rw [mul_smul_comm, mul_one]
      rw [hrec, hsmul, frobTrace_comm_T S p (m + 2)]
      abel

/-- The pencil is a two-sided inverse of the local series: `(1 − T_p X + p X²)·(Σ_k T_{p^k} X^k) = 1`
(the recursion has `T_p` on the left, so this is the direct order; `localSeries_mul_pencil` is the other). -/
theorem pencil_mul_localSeries (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    pencil S p * localSeries S p = 1 := by
  have key : pencil S p * localSeries S p
      = localSeries S p - PowerSeries.C (S.T p) * (PowerSeries.X ^ 1 * localSeries S p)
        + PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ)) *
          (PowerSeries.X ^ 2 * localSeries S p) := by
    unfold pencil
    noncomm_ring
  rw [key]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_one]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul']
  simp only [localSeries, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [S.T_one]
  | 1 =>
      rw [if_pos (le_refl 1), if_neg (by omega : ¬ (2 : ℕ) ≤ 1)]
      simp [S.T_one]
  | m + 2 =>
      have h1 : (1 : ℕ) ≤ m + 2 := by omega
      have h2 : (2 : ℕ) ≤ m + 2 := by omega
      rw [if_pos h1, if_pos h2]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub1, hsub2, S.recursion p m hp hN, smul_mul_assoc, one_mul]
      abel

/-- **The Frobenius trace series is the log-derivative of the Euler product**:
`Σ_{k≥1} Tr(F_p^k) X^k = (T_p X − 2p X²)·Σ_k T_{p^k} X^k`. -/
theorem frobSeries_eq (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    frobSeries S p
      = (PowerSeries.C (S.T p) * PowerSeries.X
          - PowerSeries.C (((2 : ℤ) * p) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2)
        * localSeries S p := by
  rw [← mul_one (frobSeries S p), ← pencil_mul_localSeries S p hp hN, ← mul_assoc,
      frobSeries_mul_pencil]

/-! ## §4 The photon Frobenius -/

/-- **The photon's Frobenius traces**: `Tr(F_p^k) 𝟙 = (1 + p^k) 𝟙` — the photon Frobenius is `diag(1, p)`. -/
theorem frobTrace_photon (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) (k : ℕ) :
    frobTrace S p k *ᵥ photon H = ((1 : ℤ) + (p : ℤ) ^ k) • photon H := by
  unfold photon
  induction k using Nat.twoStepInduction with
  | zero =>
      rw [frobTrace_zero, pow_zero]
      have h2 : (2 : Matrix (Fin H) (Fin H) ℤ) = 1 + 1 := by norm_num
      rw [h2, Matrix.add_mulVec, Matrix.one_mulVec, add_smul, one_smul]
  | one =>
      rw [frobTrace_one, S.ward_prime p hp hN, pow_one, add_comm]
  | more n ih1 ih2 =>
      rw [frobTrace_add_two, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ih2,
          ih1, Matrix.mulVec_smul, S.ward_prime p hp hN, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring

/-- The photon companion `[[p+1, −p],[1, 0]]` has characteristic polynomial `(X − 1)(X − p)`: eigenvalues `1`
and `p`, the weights `0` and `2` — non-unitary after `/√p` by exactly `√p`, determinant `1`. -/
theorem photon_frobenius_charpoly (p : ℕ) :
    (!![(p : ℤ) + 1, -(p : ℤ); 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).charpoly
      = (X - 1) * (X - C (p : ℤ)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two_of]
  simp
  ring

/-! ## §5 At 167, on the tree's literals -/

open ClassicalRH.BrandtData ClassicalRH.HeckeComposition

/-- `Tr(F_2²) = T_4 − 2 = T_2² − 4` at 167: the closed form and the recursion agree on the literals. -/
theorem frob2_167 :
    B4 - (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) = B167 * B167 - (4 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  decide

end RHClose.FrobeniusTrace
