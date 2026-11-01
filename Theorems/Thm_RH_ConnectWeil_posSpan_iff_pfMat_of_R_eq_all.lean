-- GENERATED statement from intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean@864e3fa (whole file; namespace RH.ConnectWeil; imports the sealed unit-20/22 vendored modules PhotonSplit, EvenGround, WidenCore as they are) :: RH.ConnectWeil.posSpan_iff_pfMat_of_R_eq_all
-- (intake copy intake/raw/plans_2026-11-01/connect_weil/ConnectWeil.lean; laid out at the pin as module Plans.Nov01.ConnectWeil = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectWeil_posSpan_iff_pfMat_of_R_eq_all
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

/-- K4, unconditional: with `R = c·x₀ = −1/2` positivity on the span is exactly photon-free positivity. -/
@[blueprint "thm:rh-connectweil-posspan-iff-pfmat-of-r-eq-all"]
theorem posSpan_iff_pfMat_of_R_eq_all {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (x : ℝ) (x₀ : ι → ℝ) (hx : gram x φ *ᵥ x₀ = poleVec φ)
    (hR : poleVec φ ⬝ᵥ x₀ = -1 / 2) : PosSpan x φ ↔ PFMat x φ := by p2m_exact_reverting @P2MW.S_RH_ConnectWeil_posSpan_iff_pfMat_of_R_eq_all.solution

end

end RH.ConnectWeil
