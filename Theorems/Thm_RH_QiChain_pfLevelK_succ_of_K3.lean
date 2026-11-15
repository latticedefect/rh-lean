-- GENERATED statement from intake/raw/plans_2026-11-11/qi_chain/QiChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi chain: QiChain) :: RH.QiChain.pfLevelK_succ_of_K3
-- (intake copy intake/raw/plans_2026-11-11/qi_chain/QiChain.lean; laid out at the pin as module Plans.Nov11.QiChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiChain_pfLevelK_succ_of_K3
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_QiChain
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiChain

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **The transfer step.** A gap `λ` at level `n` and K3 at step `n` with the same `λ` give `PFLevelK (n + 1)`. Proof
path: the `ℚ(i)` analogue of the widening step; its input K3 is measured to hold at steps 2–4 and to fail from step 5. -/
@[blueprint "thm:rh-qichain-pflevelk-succ-of-k3"]
theorem pfLevelK_succ_of_K3 {n lam : ℝ} (hgap : GapK n lam) (hK3 : K3Step n lam) : PFLevelK (n + 1) := by p2m_exact_reverting @P2MW.S_RH_QiChain_pfLevelK_succ_of_K3.solution

end

end RH.QiChain
