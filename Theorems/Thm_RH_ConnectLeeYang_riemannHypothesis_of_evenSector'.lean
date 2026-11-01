-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/WeilBridge.lean@ccc75e8 (whole file, lines reordered 20-44, 1-19, 45-342: the import block first, then the header comment, so the vendored module starts with its imports; namespace RH.ConnectLeeYang) :: RH.ConnectLeeYang.riemannHypothesis_of_evenSector'
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/WeilBridge.lean; laid out at the pin as module Plans.Nov01.WeilBridge = config preamble + lines 20-44, 1-19, 45-342 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_riemannHypothesis_of_evenSector'
import Definitions.Def_RH_WeilParity_Sectors
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ConnectLeeYang

section
open MeasureTheory
open scoped ArithmeticFunction ComplexConjugate Convolution
variable {x : ℝ} {g : ℝ → ℝ}

/-- RH from the even sector alone, with `harch` discharged by the sealed `archIntegrable_conv`. -/
@[blueprint "thm:rh-connectleeyang-riemannhypothesis-of-evensector"]
theorem riemannHypothesis_of_evenSector' (heven : RH.WeilParity.EvenSectorPositive) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_riemannHypothesis_of_evenSector'.solution

end

end RH.ConnectLeeYang
