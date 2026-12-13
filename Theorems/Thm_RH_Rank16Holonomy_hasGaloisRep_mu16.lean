-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.hasGaloisRep_mu16
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_hasGaloisRep_mu16
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Rank16Holonomy

section
open RH.GluedGenus

/-- `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⊕_{j=4}^{10} εʲ ⊕ ε⁷` has Frobenius traces `mu16 p` outside `S ∪ {ℓ}`: the
`(405, −286)` eigen-system has a Galois representation. -/
@[blueprint "thm:rh-rank16holonomy-hasgaloisrep-mu16"]
theorem hasGaloisRep_mu16 (ℓ : ℕ) [Fact ℓ.Prime] (χ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ)
    (hχc : Continuous fun σ => (χ σ : PadicAlgCl ℓ))
    (hχF : ∀ p, p.Prime → p ≠ ℓ → ∀ σ, IsFrobeniusAt σ p → (χ σ : PadicAlgCl ℓ) = p)
    (ρΔ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hΔc : Continuous fun σ => (ρΔ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))
    (hΔF : ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρΔ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (tau p)) :
    HasGaloisRep 16 mu16 := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_hasGaloisRep_mu16.solution

end

end RH.Rank16Holonomy
