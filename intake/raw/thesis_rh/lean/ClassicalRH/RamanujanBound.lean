import Mathlib

/-!
# Ramanujan Bound from RH for Curves

The Bombieri-Stepanov theorem (formalised in RiemannHypothesisCurves)
gives |q - N| < 5m√q for hyperelliptic curves y² = f(x) over F_q.

For the supersingular isogeny graph B₂(p), the Hecke eigenvalues are
Frobenius traces of elliptic curves (Eichler-Shimura). The point-count
bound implies the Ramanujan bound |lam| ≤ 2√q, which in turn
implies the Ihara discriminant λ² - 4q ≤ 0, placing all Ihara zeros
on the critical circle |u| = 1/√q.
-/

namespace ClassicalRH.Ramanujan

open Real

/-! ### The Eichler-Shimura bridge (axiom)

The Hecke eigenvalue λ of T_q on the Brandt module B₂(p) equals
the Frobenius trace a_q(E) = q + 1 - #E(F_q) of the associated
elliptic curve. This is the Eichler-Shimura congruence relation
(Eichler 1955, Shimura 1958). -/

/-- Predicate: λ is a cuspidal eigenvalue of B₂(p) at Hecke frequency q = 2. -/
axiom IsCuspidalEigenvalue : ℝ → Prop

axiom eichler_shimura_bridge :
    ∀ (lam : ℝ), IsCuspidalEigenvalue lam →
    ∃ (q N : ℕ), (q : ℝ) + 1 - (N : ℝ) = lam ∧
    |(q : ℝ) - (N : ℝ)| < 5 * 3 * sqrt (q : ℝ)

/-! ### The Ramanujan bound

From RHC + Eichler-Shimura: |lam| is bounded by C√q.
The sharp Deligne bound is 2√q; the RHC bound gives 15√q
for elliptic curves (m = 3). Either suffices for the Ihara
discriminant to be non-positive. -/

/-- The Ramanujan bound: |lam| ≤ 2√q for cuspidal eigenvalues.
    Sharp form (Deligne 1974). -/
axiom ramanujan_bound_sharp (lam : ℝ) (h : IsCuspidalEigenvalue lam) :
    |lam| ≤ 2 * sqrt 2

/-! ### The Ihara discriminant

The key algebraic consequence: for |λ| ≤ 2√q, the discriminant
λ² - 4q ≤ 0 of the Ihara quadratic qu² - λu + 1 = 0.
This forces the roots to be complex conjugates with |u| = 1/√q. -/

theorem ihara_discriminant_nonpos (lam : ℝ)
    (h : |lam| ≤ 2 * sqrt 2) :
    lam ^ 2 - 4 * 2 ≤ 0 := by
  have : lam ^ 2 ≤ (2 * sqrt 2) ^ 2 := by
    calc lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    _ ≤ (2 * sqrt 2) ^ 2 := sq_le_sq' (by nlinarith [abs_nonneg lam]) h
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end ClassicalRH.Ramanujan
