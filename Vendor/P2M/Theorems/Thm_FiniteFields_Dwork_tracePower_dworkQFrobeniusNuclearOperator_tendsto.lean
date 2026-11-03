import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_NuclearOperator
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_tracePower_dworkQFrobeniusNuclearOperator_tendsto

open Filter Topology
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
variable {d : ℕ} (w : PositiveMonomialWeight d)

theorem FiniteFields.Dwork.tracePower_dworkQFrobeniusNuclearOperator_tendsto (f : MonomialIndex d →₀ k)
    (power : ℕ+) :
    Tendsto (fun bound =>
        finiteKernelPowerTrace w (dworkQFrobeniusKernel k p w f) (power : ℕ) bound) atTop
      (nhds (NuclearOperator.tracePower w (dworkQFrobeniusNuclearOperator k p w f) power)) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_tracePower_dworkQFrobeniusNuclearOperator_tendsto.solution
