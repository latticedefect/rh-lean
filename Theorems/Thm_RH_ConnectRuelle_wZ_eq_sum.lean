-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.wZ_eq_sum
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_wZ_eq_sum
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology

/-- **Fourier form.**  `wZ` is a finite exponential sum with the *positive* weights `exp(-2 beta cut(S))`:
the Fourier transform of a finite positive atomic measure on the points `sigma (w(S) - Omega/2)`. -/
@[blueprint "thm:rh-connectruelle-wz-eq-sum"]
theorem wZ_eq_sum (n : ℕ) (J : Fin n → Fin n → ℝ) (β σ : ℝ) (ω : Fin n → ℝ) (c t : ℂ) :
    wZ n J β σ ω c t =
      c * ∑ S : Finset (Fin n),
        (Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) : ℂ) *
          Complex.exp (I * ((σ * (∑ i ∈ S, ω i - (∑ i, ω i) / 2) : ℝ) : ℂ) * t) := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_wZ_eq_sum.solution

end

end RH.ConnectRuelle
