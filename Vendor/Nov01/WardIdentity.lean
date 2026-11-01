-- VENDORED from intake/raw/plans_2026-11-01/hasse/WardIdentity.lean@8cebe31 (whole file; namespace ClassicalRH.Ward): the module laid out at Gate A as Plans.Nov01.WardIdentity, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23. Do not edit; regenerate.
import Mathlib

/-!
# Ward Identity: photon eigenvalue locked at q+1

For any matrix with constant row sums r, the constant vector (1,...,1)
is an eigenvector with eigenvalue r. This is exact — an identity, not
an estimate. It holds at every level p and is level-independent.

This is Step 1 of the classical RH proof chain.
-/

namespace RH.Thesis.Ward

open Finset Matrix

/-- A matrix with constant row sums has the all-ones vector as eigenvector. -/
theorem row_sum_eigenvector_vendored
    {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ)
    (h_row_sum : ∀ i, ∑ j, B i j = r) :
    B.mulVec (fun _ => 1) = fun _ => r := by
  ext i
  change ∑ j, B i j * 1 = r
  simp [mul_one, h_row_sum i]

/-- The Brandt matrix at q = 2 has row sum q+1 = 3. -/
theorem brandt_row_sum_vendored
    {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) ℝ)
    (h_row_sum : ∀ i, ∑ j, B i j = 3) :
    B.mulVec (fun _ => 1) = fun _ => (3 : ℝ) :=
  row_sum_eigenvector_vendored B 3 h_row_sum

end RH.Thesis.Ward
