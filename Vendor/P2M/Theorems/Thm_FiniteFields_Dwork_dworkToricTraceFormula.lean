import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_TraceFormula
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_dworkToricTraceFormula

open Filter Topology
open FiniteFields.Dwork
variable (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
attribute [local instance] dw5cResiduePrimeAlgebra
variable {d : ℕ} (w : PositiveMonomialWeight d)
variable (k₀ : Type) [Field k₀] [CharP k₀ p] [Finite k₀]
attribute [local instance] dw4eExtensionCharP

theorem FiniteFields.Dwork.dworkToricTraceFormula (f : MonomialIndex d →₀ k₀)
    (w' : PositiveMonomialWeight (d + 1)) (n : ℕ) :
    ((Nat.card k₀ ^ (n + 1) - 1 : ℕ) : DworkCyclotomicField k₀ p) ^ (d + 1)
        * NuclearOperator.tracePower w'
            (dworkQFrobeniusNuclearOperator k₀ p w' (dworkAuxiliaryPolynomial (k := k₀) f))
            ⟨n + 1, Nat.succ_pos n⟩
      = ((Nat.card k₀ ^ (n + 1) : ℕ) : DworkCyclotomicField k₀ p)
          * (toricHypersurfacePointCount k₀ p f n : DworkCyclotomicField k₀ p)
        - ((Nat.card k₀ ^ (n + 1) - 1 : ℕ) : DworkCyclotomicField k₀ p) ^ d := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_dworkToricTraceFormula.solution
