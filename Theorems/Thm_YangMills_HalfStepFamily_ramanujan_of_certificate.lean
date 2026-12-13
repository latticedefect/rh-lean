-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.HalfStepFamily.ramanujan_of_certificate
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HalfStepFamily_ramanujan_of_certificate
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills

noncomputable section
open Finset

/-- **A certificate proves the bound.** For a family on `Fin n` with integer masses `m`: positive integers `T`,
`N`, nonnegative integers `a_k` and integer vectors `v_k` with

  `N · (T (4q M − Bᵀ M B) + (q − 1)² m mᵀ) = Σ a_k v_k v_kᵀ`, entry by entry,

`B` the table and `M` the diagonal matrix of the masses. Then `N T (4q Σ m u² − Σ m (Bu)²)` is a sum of squares
whenever `Σ m u = 0`. -/
@[blueprint "thm:yangmills-halfstepfamily-ramanujan-of-certificate"]
theorem HalfStepFamily.ramanujan_of_certificate {n r : ℕ} (F : HalfStepFamily (Fin n)) (m : Fin n → ℕ)
    (hm : ∀ i, F.mass i = (m i : ℝ)) (T N : ℤ) (hT : 0 < T) (hN : 0 < N) (a : Fin r → ℤ)
    (ha : ∀ k, 0 ≤ a k) (V : Fin r → Fin n → ℤ)
    (entry : ∀ i j : Fin n,
      N * (T * (4 * (F.q : ℤ) * (if i = j then (m i : ℤ) else 0)
            - ∑ k, (m k : ℤ) * (F.count k i : ℤ) * (F.count k j : ℤ))
          + ((F.q : ℤ) - 1) ^ 2 * ((m i : ℤ) * (m j : ℤ)))
        = ∑ k, a k * V k i * V k j) : F.Ramanujan := by p2m_exact_reverting @P2MW.S_YangMills_HalfStepFamily_ramanujan_of_certificate.solution

end

end YangMills
