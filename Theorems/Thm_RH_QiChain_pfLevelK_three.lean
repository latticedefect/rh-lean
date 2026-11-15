-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.pfLevelK_three
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_pfLevelK_three
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **`PFLevelK 3`, unconditionally.** Photon-free positivity of the `ℚ(i)` form at level 3, from the level-3 bound and
the `RH.LevelThree.KernelBlock.pfLevel_three_kernel`. Proof path: the base of the `ℚ(i)` ladder. -/
@[blueprint "thm:rh-qichain-pflevelk-three"]
theorem pfLevelK_three : PFLevelK 3 := by p2m_exact_reverting @P2MW.S_RH_QiChain_pfLevelK_three.solution

end

end RH.QiChain
