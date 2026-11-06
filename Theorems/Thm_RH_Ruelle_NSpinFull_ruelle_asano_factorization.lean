-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.ruelle_asano_factorization
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_ruelle_asano_factorization
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- **Ruelle-Asano factorization**: if the uncoupled product ∏(1+zᵢ) is
    nonvanishing, then the Ising partition function is nonvanishing.

    Proven from `ruelle_core` — the uncoupled-product hypothesis is not
    needed by `ruelle_core` (which proves nonvanishing unconditionally
    from the ferromagnetic structure), but is kept in the statement for
    compatibility with `lee_yang_n_spin_ferromagnetic` below. -/
@[blueprint "thm:rh-ruelle-nspinfull-ruelle-asano-factorization"]
theorem ruelle_asano_factorization
    (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    (Finset.univ.prod fun i => 1 + z i) ≠ 0 → isingZ n J β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_ruelle_asano_factorization.solution

end

end RH.Ruelle.NSpinFull
