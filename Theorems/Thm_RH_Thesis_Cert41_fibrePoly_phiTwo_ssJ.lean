-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Cert41.lean@ccc75e8 (whole file; namespace RH.Thesis.Cert41) :: RH.Thesis.Cert41.fibrePoly_phiTwo_ssJ
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Cert41.lean; laid out at the pin as module Plans.Nov01.Cert41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Cert41_fibrePoly_phiTwo_ssJ
import Definitions.Def_RH_Thesis_Cert41
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.ZMod.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_FibrePoly

namespace RH.Thesis.Cert41

section
open Polynomial ModularCurve Finset

/-- **`B₂(41)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over the field `FP`, FLT's
`fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ (brandt i j)`. -/
@[blueprint "thm:thesis-cert41-fibrepoly-phitwo-ssj"]
theorem fibrePoly_phiTwo_ssJ (i : Fin 4) :
    fibrePoly phiTwo (ssJ i) = ∏ j, (X - C (ssJ j)) ^ (brandt i j).toNat := by p2m_exact_reverting @P2MW.S_RH_Thesis_Cert41_fibrePoly_phiTwo_ssJ.solution

end

end RH.Thesis.Cert41
