-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.index_stabilizer_sqrt_neg
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_index_stabilizer_sqrt_neg
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal

namespace RH.GluedGenus

section
open scoped Classical

open MulAction in
/-- For `x² = -D`, `D > 0`, in an algebraic closure `L` of `ℚ`, the stabilizer of `x` in `Gal(L/ℚ)` has index 2: the orbit
of `x` is `{x, -x}`. -/
@[blueprint "thm:rh-gluedgenus-index-stabilizer-sqrt-neg"]
theorem index_stabilizer_sqrt_neg {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [IsAlgClosure ℚ L] {D : ℕ}
    (hD : 0 < D) {x : L} (hx : x ^ 2 = -(D : L)) : (stabilizer Gal(L/ℚ) x).index = 2 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_index_stabilizer_sqrt_neg.solution

end

end RH.GluedGenus
