import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_Meromorphy
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_dworkToricZeta_isPadicMeromorphic

open PowerSeries
open FiniteFields.Dwork
variable (k₀ : Type) (p : ℕ) [Fact p.Prime] [Field k₀] [CharP k₀ p] [Finite k₀]
variable {d : ℕ}

theorem FiniteFields.Dwork.dworkToricZeta_isPadicMeromorphic (f : MonomialIndex d →₀ k₀)
    (w' : PositiveMonomialWeight (d + 1)) :
    IsPadicMeromorphic
      (PowerSeries.map (algebraMap ℚ (DworkCyclotomicField k₀ p))
        (toricHypersurfaceZetaSeries k₀ p f)) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_dworkToricZeta_isPadicMeromorphic.solution
