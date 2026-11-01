-- GENERATED statement from intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean@864e3fa (whole file; namespace RH.Thesis.FLT167; brandt167 = the frozen RH.Thesis.Ramanujan167.brandt167 by the recorded source patches) :: RH.Thesis.FLT167.fibrePoly_phiTwo_ssJ
-- (intake copy intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean; laid out at the pin as module Plans.Nov01.Brandt167Isogeny = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FLT167_fibrePoly_phiTwo_ssJ
import Definitions.Def_RH_Thesis_FLT167
import Definitions.Def_RH_Thesis_Ramanujan167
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

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset
open RH.Thesis.Ramanujan167

/-- **`B₂(167)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over the field `𝔽₁₆₇[i]`, FLT's
`fibrePoly phiTwo (ssJ i) = ∏ⱼ (X − C (ssJ j)) ^ (brandt167 i j)`. -/
@[blueprint "thm:thesis-flt167-fibrepoly-phitwo-ssj"]
theorem fibrePoly_phiTwo_ssJ (i : Fin 15) :
    fibrePoly phiTwo (ssJ i) = ∏ j, (X - C (ssJ j)) ^ (brandt167 i j).toNat := by p2m_exact_reverting @P2MW.S_RH_Thesis_FLT167_fibrePoly_phiTwo_ssJ.solution

end

end RH.Thesis.FLT167
