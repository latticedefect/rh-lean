-- GENERATED statement from intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean@864e3fa (whole file; namespace RH.ConnectWeil; imports the sealed unit-20/22 vendored modules PhotonSplit, EvenGround, WidenCore as they are) :: RH.ConnectWeil.archWin_all
-- (intake copy intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean; laid out at the pin as module Plans.Nov01.ConnectWeil = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectWeil_archWin_all
import Definitions.Def_RH_ConnectWeil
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

/-- **The arch integrand is integrable for every window.** `ĝ` decays like `(1+τ²)⁻¹` (it is the Fourier transform of a
Schwartz function), `k` grows at most linearly (from the series `Σ termK`), and `(1+τ²)⁻¹` is integrable. -/
@[blueprint "thm:rh-connectweil-archwin-all"]
theorem archWin_all (y : ℝ) : ArchWin y := by p2m_exact_reverting @P2MW.S_RH_ConnectWeil_archWin_all.solution

end

end RH.ConnectWeil
