-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: BrandtGenus) :: RH.GluedGenus.heckeAt_brandtGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean; laid out at the pin as module Plans.Dec12.BrandtGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_heckeAt_brandtGenus
import Definitions.Def_U64_BrandtGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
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

/-- **The gluing operator of the quaternion genus is the Brandt matrix**: `heckeAt (brandtGenus R) p` is
`classSetHeckeMatrix (R̂^×) (primeHeckeSet R p)` with its entries read in `ℚ` (they are counts, so nothing is lost). On the
proof path it is the step that lets the Čerednik–Drinfeld theorem, stated for the Brandt matrix, speak about the genus. -/
@[blueprint "thm:rh-gluedgenus-heckeat-brandtgenus"]
theorem heckeAt_brandtGenus (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))]
    (p : ℕ) (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    heckeAt (brandtGenus R) p i j =
      ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j : ℤ) : ℚ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_heckeAt_brandtGenus.solution

end

end RH.GluedGenus
