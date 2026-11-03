import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_LeafIntegrals_integral_right

open MeasureTheory Real Set

theorem Zeta23.LeafIntegrals.integral_right (T : ℝ) (hT : 0 < T) :
    ∫ τ in T..(2 * T), ((1 + (2 * T - τ)) ^ 2)⁻¹ ≤ 1 := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_LeafIntegrals_integral_right.solution

