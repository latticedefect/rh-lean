-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.primeCombChi_three
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_primeCombChi_three
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- On a level-3 window the twisted comb vanishes: `Λ(1) = 0`, `χ₋₄(2) = 0` (2 ramifies), and `A_g(log 3) = 0` at the
support edge (`RH.Stitch.B2.autocorr_endpoint_zero`). -/
@[blueprint "thm:rh-plans-dedekindgaussian-primecombchi-three"]
theorem primeCombChi_three (g : ℝ → ℝ) (hg : IsWindow 3 g) : primeCombChi 3 g = 0 := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_primeCombChi_three.solution

end

end RH.Plans.DedekindGaussian
