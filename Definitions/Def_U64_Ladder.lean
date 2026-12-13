-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.ladder, RH.GluedGenus.photonEigen, RH.GluedGenus.matterEigen16
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.GluedGenus

section
open Finset

/-- The trace of the `d`-step ladder `[d]` at `p = s²`: `∑_{j<d} s^{2j − (d−1)}`, i.e. `p` to the powers
`(d−1)/2, …, −(d−1)/2`. On the proof path it is the unit of the ladder reading of the gluing eigenvalues. -/
noncomputable def ladder (d : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range d, s ^ ((2 * j : ℤ) - ((d : ℤ) - 1))

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- The photon eigenvalue of a genus of rank `2n` at `p`: `1 + p + ⋯ + p^{2n−2} + p^{n−1}`. -/
def photonEigen (n p : ℕ) : ℕ := ∑ j ∈ range (2 * n - 1), p ^ j + p ^ (n - 1)

end

end RH.GluedGenus

namespace RH.GluedGenus

section
open Finset

/-- The predicted matter eigenvalue of rank 16 at `p`, for `Δ`-coefficient `t = τ(p)`:
`t(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. -/
def matterEigen16 (t p : ℚ) : ℚ := t * (1 + p + p ^ 2 + p ^ 3) + ∑ j ∈ range 7, p ^ (j + 4) + p ^ 7

end

end RH.GluedGenus
