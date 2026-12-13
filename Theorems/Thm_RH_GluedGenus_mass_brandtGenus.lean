-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: BrandtGenus) :: RH.GluedGenus.mass_brandtGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean; laid out at the pin as module Plans.Dec12.BrandtGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_mass_brandtGenus
import Definitions.Def_U64_BrandtGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph

namespace RH.GluedGenus

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld
variable {a b : ℚ}

/-- The mass of the quaternion genus is `∑ᵢ 1 / classWeight i`, Eichler's mass. -/
@[blueprint "thm:rh-gluedgenus-mass-brandtgenus"]
theorem mass_brandtGenus (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))] :
    mass (brandtGenus R) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer R),
        1 / ((classWeight (Submodule.finiteIdeleStabilizer R) R i : ℕ) : ℚ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_mass_brandtGenus.solution

end

end RH.GluedGenus
