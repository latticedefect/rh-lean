-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Cyclotomic16) :: RH.Rank16Holonomy.cycZl_frob
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean; laid out at the pin as module Plans.Dec13.Cyclotomic16 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_cycZl_frob
import Definitions.Def_U64_Cyclotomic16
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- `cycZl ℓ` takes the value `p` at every Frobenius element over `p ≠ ℓ`. -/
@[blueprint "thm:rh-rank16holonomy-cyczl-frob"]
theorem cycZl_frob (ℓ : ℕ) [Fact ℓ.Prime] {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ)
    {σ : Field.absoluteGaloisGroup ℚ} (hσ : IsFrobeniusAt σ p) :
    ((cycZl ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = p := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_cycZl_frob.solution

end

end RH.Rank16Holonomy
