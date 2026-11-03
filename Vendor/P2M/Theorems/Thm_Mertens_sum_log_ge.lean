import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Vendor.P2M.Definitions.Def_Zeta23_FromPNTPlus_EulerMaclaurin
import Vendor.P2M.Definitions.Def_Zeta23_FromPNTPlus_Mertens
import P2M.Util
import Vendor.P2M.Sol.S_Mertens_sum_log_ge

open Mertens
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log

theorem Mertens.sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by p2m_exact_reverting @_root_.P2MW.S_Mertens_sum_log_ge.solution

