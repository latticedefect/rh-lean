-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.hasGaloisRep_of_matrixRep
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_hasGaloisRep_of_matrixRep
import Definitions.Def_U64_GluedGenus
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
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

/-- A continuous matrix representation of the absolute Galois group of `ℚ` on any index type of cardinality `n`,
with Frobenius traces `a p` outside `S`, gives `HasGaloisRep n a` (reindexed to `Fin n`, made a unit-valued hom). -/
@[blueprint "thm:rh-rank16holonomy-hasgaloisrep-of-matrixrep"]
theorem hasGaloisRep_of_matrixRep {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (hcard : Fintype.card ι = n) (a : ℕ → ℚ) (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix ι ι (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous fun σ => ρ σ)
    (htr : ∀ p, p.Prime → p ∉ S → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace (ρ σ) = algebraMap ℚ (PadicAlgCl ℓ) (a p)) :
    HasGaloisRep n a := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_hasGaloisRep_of_matrixRep.solution

end

end RH.Rank16Holonomy
