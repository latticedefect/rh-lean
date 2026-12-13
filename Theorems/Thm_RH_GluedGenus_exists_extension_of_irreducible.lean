-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Intertwiner) :: RH.GluedGenus.exists_extension_of_irreducible
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean; laid out at the pin as module Plans.Dec12.Intertwiner = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_extension_of_irreducible
import Definitions.Def_U64_UnitaryTransfer
import Definitions.Def_U65_Intertwiner
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section
variable {n ℓ D : ℕ} [Fact ℓ.Prime]

/-- **The extension for an irreducible representation.** A continuous representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` into
`GL_n(ℚ̄_ℓ)` that is irreducible (its image spans all matrices) and whose traces are invariant under conjugation by some
`g₀ ∉ Gal(ℚ̄/ℚ(√-D))` extends to a continuous representation of `Gal(ℚ̄/ℚ)`. On the proof path it is the extension step of
`QuadraticDescent` for the irreducible pieces. -/
@[blueprint "thm:rh-gluedgenus-exists-extension-of-irreducible"]
theorem exists_extension_of_irreducible (hD : 0 < D) {g0 : Field.absoluteGaloisGroup ℚ} (hg0 : g0 ∉ galE D)
    (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (ht : ∀ h, (ρ (conjE hD g0 h) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace =
      (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace) :
    ∃ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧ ∀ h : galE D, ρ' h = ρ h := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_extension_of_irreducible.solution

end

end RH.GluedGenus
