-- GENERATED statement from intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean@864e3fa (whole file; namespace RH.ConnectWeil; imports the sealed unit-20/22 vendored modules PhotonSplit, EvenGround, WidenCore as they are) :: RH.ConnectWeil.riemannHypothesis_of_matrices
-- (intake copy intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean; laid out at the pin as module Plans.Nov01.ConnectWeil = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectWeil_riemannHypothesis_of_matrices
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.ConnectWeil

section
open MeasureTheory Matrix SchwartzMap
open scoped FourierTransform
open scoped ArithmeticFunction BigOperators
open RH.Thesis

/-- **RH from the matrix conditions**, with no analytic hypothesis left: if for every `n ≥ 2` and every finite family of
level-`n+1` windows the Gram matrix `A₀` is non-negative on `c^⊥`, then `RiemannHypothesis`. -/
@[blueprint "thm:rh-connectweil-riemannhypothesis-of-matrices"]
theorem riemannHypothesis_of_matrices
    (hmat : ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, IsWindow ((n : ℝ) + 1) (φ i)) →
      PFMat (n : ℝ) φ) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_ConnectWeil_riemannHypothesis_of_matrices.solution

end

end RH.ConnectWeil
