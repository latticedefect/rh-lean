-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.zeta5_primitive
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_zeta5_primitive
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- `IsPrimitiveRoot zeta5 5`. -/
@[blueprint "thm:rh-goldendigamma-zeta5-primitive"]
theorem zeta5_primitive : IsPrimitiveRoot zeta5 5 := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_zeta5_primitive.solution

end

end RH.GoldenDigamma
