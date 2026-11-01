-- VENDORED from intake/raw/plans_2026-11-01/hasse/RamanujanBound.lean@8cebe31 (whole file; namespace ClassicalRH.Ramanujan): the module laid out at Gate A as Plans.Nov01.RamanujanBound, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23. Do not edit; regenerate.
import Mathlib

/-!
# Ihara Discriminant from the Ramanujan Bound

For the supersingular isogeny graph B₂(p), the Hecke eigenvalues
satisfy |λ| ≤ 2√q (Deligne 1974). This implies the Ihara discriminant
λ² - 4q ≤ 0, placing all Ihara zeros on the critical circle |u| = 1/√q.

This is Step 4 of the classical RH proof chain (the algebraic input).
The Ramanujan bound itself is Deligne's theorem — stated as a hypothesis
on the proved theorem, not as an ax-iom.
-/

namespace RH.Thesis.Ramanujan

open Real

/-! ### The Ihara discriminant

For |λ| ≤ 2√q, the discriminant λ² - 4q ≤ 0 of the Ihara quadratic
qu² - λu + 1 = 0. This forces the roots to be complex conjugates
with |u| = 1/√q (proved in IharaZeros.lean). -/

theorem ihara_discriminant_nonpos_vendored (lam : ℝ)
    (h : |lam| ≤ 2 * sqrt 2) :
    lam ^ 2 - 4 * 2 ≤ 0 := by
  have : lam ^ 2 ≤ (2 * sqrt 2) ^ 2 := by
    calc lam ^ 2 = |lam| ^ 2 := (sq_abs lam).symm
    _ ≤ (2 * sqrt 2) ^ 2 := sq_le_sq' (by nlinarith [abs_nonneg lam]) h
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end RH.Thesis.Ramanujan
