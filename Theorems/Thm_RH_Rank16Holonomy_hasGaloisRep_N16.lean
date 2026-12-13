-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.hasGaloisRep_N16
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_hasGaloisRep_N16
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- `⊕_{j=0}^{14} εʲ ⊕ ε⁷` has Frobenius traces `N16 p` outside `{ℓ}`: the constants' eigen-system has a Galois
representation. -/
@[blueprint "thm:rh-rank16holonomy-hasgaloisrep-n16"]
theorem hasGaloisRep_N16 (ℓ : ℕ) [Fact ℓ.Prime] (χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ)
    (hχc : Continuous fun σ => (χ σ : PadicAlgCl ℓ))
    (hχF : ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = p) :
    HasGaloisRep 16 N16 := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_hasGaloisRep_N16.solution

end

end RH.Rank16Holonomy
