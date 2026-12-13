-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Cyclotomic16) :: RH.Rank16Holonomy.cyclotomicCharacter_eq_natCast
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Cyclotomic16.lean; laid out at the pin as module Plans.Dec13.Cyclotomic16 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_cyclotomicCharacter_eq_natCast
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Aut
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal

namespace RH.Rank16Holonomy

section

/-- A ring automorphism of `ℚ̄` acting by `t ↦ t^p` on every `ℓⁿ`-th root of unity has cyclotomic character `p`. -/
@[blueprint "thm:rh-rank16holonomy-cyclotomiccharacter-eq-natcast"]
theorem cyclotomicCharacter_eq_natCast (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ)
    (g : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ)
    (hg : ∀ (n : ℕ) (t : AlgebraicClosure ℚ), t ^ (ℓ ^ n) = 1 → g t = t ^ p) :
    ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = p := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_cyclotomicCharacter_eq_natCast.solution

end

end RH.Rank16Holonomy
