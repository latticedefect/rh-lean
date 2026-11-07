-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.exists_degenerate_of_not_pfMat
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_exists_degenerate_of_not_pfMat
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.Flips

section
open Matrix
open RH.Thesis RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- For `n ≥ 1`, a family `φ` of level-`(n+1)` windows with continuous undilated path and nonzero pole vector along it, and `¬ PFMat n φ`, there is `t ∈ [2, n+1]` where the path Gram form is positive semidefinite and degenerate on the orthogonal complement of the pole vector. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-exists-degenerate-of-not-pfmat"]
theorem exists_degenerate_of_not_pfMat {n : ℕ} (hn : 1 ≤ n) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow ((n : ℝ) + 1) (φ i))
    (hcont : DilationContinuous (undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1))
    (hc0 : ∀ t ∈ Set.Icc 2 ((n : ℝ) + 1), pathPole (undilate ((n : ℝ) + 1) φ) t ≠ 0)
    (hfail : ¬ PFMat (n : ℝ) φ) :
    ∃ t ∈ Set.Icc 2 ((n : ℝ) + 1),
      PSDOn (pathGram (undilate ((n : ℝ) + 1) φ) t) (pathPole (undilate ((n : ℝ) + 1) φ) t) ∧
      ¬ NondegOn (pathGram (undilate ((n : ℝ) + 1) φ) t) (pathPole (undilate ((n : ℝ) + 1) φ) t) := by p2m_exact_reverting @P2MW.S_RH_Flips_exists_degenerate_of_not_pfMat.solution

end

end RH.Flips
