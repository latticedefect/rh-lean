-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo) :: RH.GluedGenus.exists_extension_galE
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean; laid out at the pin as module Plans.Dec12.IndexTwo = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_extension_galE
import Definitions.Def_U64_IndexTwo
import Definitions.Def_U64_UnitaryTransfer
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Defs

namespace RH.GluedGenus

section
open scoped Classical

/-- **A representation of `Gal(ℚ̄/ℚ(√-D))` extends to `Gal(ℚ̄/ℚ)`.** Given a continuous `ρ : Gal(ℚ̄/ℚ(√-D)) →* GL_ι(ℚ̄_ℓ)`
(`ι` any finite index type, with any decidable equality),
an element `g₀` outside it and `B` with `ρ(g₀ h g₀⁻¹) = B ρ(h) B⁻¹` and `B² = ρ(g₀²)`, there is a continuous
`ρ̃ : Gal(ℚ̄/ℚ) →* GL_n(ℚ̄_ℓ)` equal to `ρ` on `Gal(ℚ̄/ℚ(√-D))` with `ρ̃(g₀) = B`. So `ρ̃` has the traces of `ρ` at every
Frobenius element in `Gal(ℚ̄/ℚ(√-D))`. On the proof path it is the extension step of `QuadraticDescent`. -/
@[blueprint "thm:rh-gluedgenus-exists-extension-gale"]
theorem exists_extension_galE {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ D : ℕ} [Fact ℓ.Prime] (hD : 0 < D)
    {g0 : Field.absoluteGaloisGroup ℚ} (hg0 : g0 ∉ galE D) (ρ : galE D →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix ι ι (PadicAlgCl ℓ)))
    (B : Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ))
    (hconj : ∀ h, h ∈ galE D → extendOne ρ (g0 * h * g0⁻¹) = B * extendOne ρ h * B⁻¹)
    (hsq : B * B = extendOne ρ (g0 * g0)) :
    ∃ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ' σ : Matrix ι ι (PadicAlgCl ℓ))) ∧
      (∀ h : galE D, ρ' h = ρ h) ∧ ρ' g0 = B := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_extension_galE.solution

end

end RH.GluedGenus
