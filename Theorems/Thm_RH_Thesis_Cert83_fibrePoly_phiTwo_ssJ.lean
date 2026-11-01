-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Cert83.lean@ccc75e8 (whole file; namespace RH.Thesis.Cert83) :: RH.Thesis.Cert83.fibrePoly_phiTwo_ssJ
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Cert83.lean; laid out at the pin as module Plans.Nov01.Cert83 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Cert83_fibrePoly_phiTwo_ssJ
import Definitions.Def_RH_Thesis_Cert83
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_FibrePoly

namespace RH.Thesis.Cert83

section
open Polynomial ModularCurve Finset

/-- **`B₂(83)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over the field `FP`, FLT's
`fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ (brandt i j)`. -/
@[blueprint "thm:thesis-cert83-fibrepoly-phitwo-ssj"]
theorem fibrePoly_phiTwo_ssJ (i : Fin 8) :
    fibrePoly phiTwo (ssJ i) = ∏ j, (X - C (ssJ j)) ^ (brandt i j).toNat := by p2m_exact_reverting @P2MW.S_RH_Thesis_Cert83_fibrePoly_phiTwo_ssJ.solution

end

end RH.Thesis.Cert83
