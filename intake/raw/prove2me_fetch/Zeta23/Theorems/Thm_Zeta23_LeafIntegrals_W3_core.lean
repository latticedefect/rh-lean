import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory Real Set

theorem Zeta23.LeafIntegrals.W3_core (ψ : ℝ → ℝ) (L c w : ℝ) (hw : 0 < w)
    (habs : ∀ r, ψ |r| = ψ r) (hnn : ∀ r, 0 ≤ ψ r) (hleL : ∀ r, ψ r ≤ L)
    (hdecay : ∀ r, r ≠ 0 → ψ r ≤ c / (w * r ^ 2)) (hint : Integrable (fun r => ψ r ^ 2)) :
    Integrable (fun r => ψ r ^ 2 * (2 + |r|) ^ 2) ∧
    ∫ r, ψ r ^ 2 * (2 + |r|) ^ 2 ≤ 18 * L ^ 2 + 18 * (c / w) ^ 2 := by sorry

