module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Backport: three `CancelDenoms` helper lemmas

Port helper (not in Math Inc's source). Math Inc's proof terms (produced by `cancel_denoms`-style tactics) refer to
`CancelDenoms.cancel_factors_eq_div`, `CancelDenoms.derive_trans`, `CancelDenoms.mul_subst`, which exist at this Mathlib
pin but are not visible from `module` files.  They are re-proved here verbatim under `SpherePacking.Backport.CancelDenoms`.
-/

namespace SpherePacking.Backport.CancelDenoms

public theorem cancel_factors_eq_div {α} [Field α] {n e e' : α}
    (h : n * e = e') (h2 : n ≠ 0) : e = e' / n :=
  eq_div_of_mul_eq h2 <| by rwa [mul_comm] at h

public theorem derive_trans {α} [Mul α] {a b c d : α} (h : a = b) (h' : c * b = d) :
    c * a = d := h ▸ h'

public theorem mul_subst {α} [CommRing α] {n1 n2 k e1 e2 t1 t2 : α}
    (h1 : n1 * e1 = t1) (h2 : n2 * e2 = t2) (h3 : n1 * n2 = k) : k * (e1 * e2) = t1 * t2 := by
  rw [← h3, mul_comm n1, mul_assoc n2, ← mul_assoc n1, h1,
      ← mul_assoc n2, mul_comm n2, mul_assoc, h2]

end SpherePacking.Backport.CancelDenoms
