-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.sign_of_two_extensions
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_sign_of_two_extensions
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.Order.Notation

namespace RH.GluedGenus

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : Type} [Fintype n]

/-- **Two extensions differ by a sign.** Two representations `r₁, r₂` of a group, equal in trace on an index-2 subgroup
`K`, with `r₁` irreducible on `K` (its image spans all matrices) and `r₂` semisimple on `K` (non-degenerate trace form),
have `tr r₂(σ) = c · tr r₁(σ)` for every `σ ∉ K`, for one `c` with `c² = 1`. -/
@[blueprint "thm:rh-gluedgenus-sign-of-two-extensions"]
theorem sign_of_two_extensions [Nonempty n] {G : Type} [Group G] (K : Subgroup G) (hK : K.index = 2)
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup n k)
    (hirr : Submodule.span k (Set.range fun κ : K => (r₁ κ : Matrix n n k)) = ⊤)
    (hss : IsTraceNondeg (r₂.comp K.subtype))
    (ht : ∀ κ : K, (r₂ κ : Matrix n n k).trace = (r₁ κ : Matrix n n k).trace) :
    ∃ c : k, c * c = 1 ∧ ∀ σ, σ ∉ K → (r₂ σ : Matrix n n k).trace = c * (r₁ σ : Matrix n n k).trace := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_sign_of_two_extensions.solution

end

end RH.GluedGenus
