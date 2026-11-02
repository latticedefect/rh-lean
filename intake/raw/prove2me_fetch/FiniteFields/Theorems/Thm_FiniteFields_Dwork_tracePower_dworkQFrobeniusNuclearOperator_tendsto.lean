import Mathlib
import Definitions.Def_FiniteFields_Dwork_NuclearOperator

open Filter Topology
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
variable {d : ℕ} (w : PositiveMonomialWeight d)

theorem FiniteFields.Dwork.tracePower_dworkQFrobeniusNuclearOperator_tendsto (f : MonomialIndex d →₀ k)
    (power : ℕ+) :
    Tendsto (fun bound =>
        finiteKernelPowerTrace w (dworkQFrobeniusKernel k p w f) (power : ℕ) bound) atTop
      (nhds (NuclearOperator.tracePower w (dworkQFrobeniusNuclearOperator k p w f) power)) := by sorry
