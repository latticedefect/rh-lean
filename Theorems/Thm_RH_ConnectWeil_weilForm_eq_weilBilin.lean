-- GENERATED statement from intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean@864e3fa (whole file; namespace RH.ConnectWeil; imports the sealed unit-20/22 vendored modules PhotonSplit, EvenGround, WidenCore as they are) :: RH.ConnectWeil.weilForm_eq_weilBilin
-- (intake copy intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean; laid out at the pin as module Plans.Nov01.ConnectWeil = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectWeil_weilForm_eq_weilBilin
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- **`weilForm` is the diagonal of `weilBilin`.** Unconditional. -/
@[blueprint "thm:rh-connectweil-weilform-eq-weilbilin"]
theorem weilForm_eq_weilBilin (x : ℝ) (g : ℝ → ℝ) : weilForm x g = weilBilin x g g := by p2m_exact_reverting @P2MW.S_RH_ConnectWeil_weilForm_eq_weilBilin.solution

end

end RH.ConnectWeil
