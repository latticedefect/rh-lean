-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Plans.Stitches.leaf_iff_definite_double
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Plans_Stitches_leaf_iff_definite_double
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Plans.Stitches.leaf_iff_definite_double`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Plans.Stitches.leaf_iff_definite_double` to the root's statement. -/
@[blueprint "thm:rh-tieout-plans-stitches-leaf-iff-definite-double"]
theorem RH.TieOut.Plans.Stitches.leaf_iff_definite_double (h : RiemannHypothesis) :
    ∃ (V : ℝ → (ℝ → ℝ) → ℝ),
      ∀ (x : ℝ), 1 < x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow x g → RH.Thesis.weilForm x g = ‖V x g‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Plans_Stitches_leaf_iff_definite_double.solution

end
