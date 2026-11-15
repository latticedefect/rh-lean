-- GENERATED statement from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour) :: RH.QiLevelFour.pfLevelK_four_of_magic
-- (intake copy intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean; laid out at the pin as module Plans.Nov11.LevelFour = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_QiLevelFour_pfLevelK_four_of_magic
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFour
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.QiLevelFour

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- **A certificate gives `PFLevelK 4`.** On pole-free level-4 windows the far cosines integrate to `0`
(`spectral_cossum_far`) and the photon kernel reads `π M₀² = 0` (`photon_reads_pole`), so
`QK g = (1/π) ∫ ĝ² (K + far cosines + c Π) ≥ 0`. Proof path: level 4 of the `ℚ(i)` ladder from a pointwise inequality in
one variable. -/
@[blueprint "thm:rh-qilevelfour-pflevelk-four-of-magic"]
theorem pfLevelK_four_of_magic (C : MagicK) : PFLevelK 4 := by p2m_exact_reverting @P2MW.S_RH_QiLevelFour_pfLevelK_four_of_magic.solution

end

end RH.QiLevelFour
