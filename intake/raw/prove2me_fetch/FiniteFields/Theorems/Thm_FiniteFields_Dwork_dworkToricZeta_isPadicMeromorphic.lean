import Mathlib
import Definitions.Def_FiniteFields_Dwork_Meromorphy

open PowerSeries
open FiniteFields.Dwork
variable (k₀ : Type) (p : ℕ) [Fact p.Prime] [Field k₀] [CharP k₀ p] [Finite k₀]
variable {d : ℕ}

theorem FiniteFields.Dwork.dworkToricZeta_isPadicMeromorphic (f : MonomialIndex d →₀ k₀)
    (w' : PositiveMonomialWeight (d + 1)) :
    IsPadicMeromorphic
      (PowerSeries.map (algebraMap ℚ (DworkCyclotomicField k₀ p))
        (toricHypersurfaceZetaSeries k₀ p f)) := by sorry
