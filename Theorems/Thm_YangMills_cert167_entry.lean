-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.cert167_entry
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_cert167_entry
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs

namespace YangMills

noncomputable section
open Finset

/-- **The certificate at `(167, 2)`, entry by entry**: `N · G = Σ a_k v_k v_kᵀ`. -/
@[blueprint "thm:yangmills-cert167-entry"]
theorem cert167_entry : ∀ i j : Fin 15,
    cert167N * (83 * (4 * (level167_two.q : ℤ) * (if i = j then (mass167 i : ℤ) else 0)
          - ∑ k, (mass167 k : ℤ) * (level167_two.count k i : ℤ) * (level167_two.count k j : ℤ))
        + ((level167_two.q : ℤ) - 1) ^ 2 * ((mass167 i : ℤ) * (mass167 j : ℤ)))
      = ∑ k, cert167a k * cert167V k i * cert167V k j := by p2m_exact_reverting @P2MW.S_YangMills_cert167_entry.solution

end

end YangMills
