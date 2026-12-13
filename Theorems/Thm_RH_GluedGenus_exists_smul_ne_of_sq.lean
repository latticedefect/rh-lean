-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice) :: RH.GluedGenus.exists_smul_ne_of_sq
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean; laid out at the pin as module Plans.Dec12.SignChoice = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_smul_ne_of_sq
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RH.GluedGenus

section

/-- An element `z` of `ℚ̄` whose square is a rational `q` that is not a square in `ℚ` is moved by some
`σ ∈ Gal(ℚ̄/ℚ)`: the elements of `ℚ̄` fixed by all of `Gal(ℚ̄/ℚ)` are the rationals. On the proof path it gives the
elements moving `√-D √-D'`, `√-D √-D''`, `√-D √-D' √-D''` in `exists_mem_galE_not_mem`. -/
@[blueprint "thm:rh-gluedgenus-exists-smul-ne-of-sq"]
theorem exists_smul_ne_of_sq {z : AlgebraicClosure ℚ} {q : ℚ}
    (hz : z ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) q) (hq : ¬ IsSquare q) :
    ∃ σ : Field.absoluteGaloisGroup ℚ, σ • z ≠ z := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_smul_ne_of_sq.solution

end

end RH.GluedGenus
