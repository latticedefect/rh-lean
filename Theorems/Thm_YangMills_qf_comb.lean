-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.qf_comb
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_qf_comb
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills

noncomputable section
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A combination of three quadratic forms is the quadratic form of the combination. -/
@[blueprint "thm:yangmills-qf-comb"]
lemma qf_comb (D E F : ι → ι → ℝ) (N T c d : ℝ) (u : ι → ℝ) :
    N * (T * (c * ∑ i, ∑ j, D i j * (u i * u j) - ∑ i, ∑ j, E i j * (u i * u j))
        + d * ∑ i, ∑ j, F i j * (u i * u j))
      = ∑ i, ∑ j, (N * (T * (c * D i j - E i j) + d * F i j)) * (u i * u j) := by p2m_exact_reverting @P2MW.S_YangMills_qf_comb.solution

end

end YangMills
