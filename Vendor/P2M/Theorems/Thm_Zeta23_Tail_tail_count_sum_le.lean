import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Vendor.P2M.Definitions.Def_Zeta23_Tail_Basic
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_tail_count_sum_le

open Finset Real
open Zeta23
open Tail

theorem Zeta23.Tail.tail_count_sum_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι) (hs : ∀ ρ ∈ s, InTail T (γ ρ)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ 4 * A₀ * Real.log (4 * T) / T := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_tail_count_sum_le.solution

