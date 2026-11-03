import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_LeafIntegrals_integral_left

open MeasureTheory Real Set

theorem Zeta23.LeafIntegrals.integral_left (T : ℝ) (hT : 0 < T) :
    ∫ τ in T..(2 * T), ((1 + (τ - T)) ^ 2)⁻¹ ≤ 1 := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_LeafIntegrals_integral_left.solution

