-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/CasimirMomentPair.lean@01dd1d1 (whole file, lines 1-87: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMomentPair.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMomentPair.off_line_zero_pair_not_posSemidef
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMomentPair.lean; laid out at the pin as module Plans.Nov01.CasimirMomentPair = config preamble + lines 1-87 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CasimirMomentPair_off_line_zero_pair_not_posSemidef
import Definitions.Def_RH_Thesis_CasimirMomentPair
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace RH.Thesis.CasimirMomentPair

noncomputable section
open Matrix

@[blueprint "thm:thesis-casimirmomentpair-off-line-zero-pair-not-possemidef"]
theorem off_line_zero_pair_not_posSemidef {s : ℂ}
    (hs : RH.Thesis.IsNontrivialZero s) (hoff : s.re ≠ 1/2) :
    ¬(pairGram (casimirPole s)).PosSemidef := by p2m_exact_reverting @P2MW.S_RH_Thesis_CasimirMomentPair_off_line_zero_pair_not_posSemidef.solution

end

end RH.Thesis.CasimirMomentPair
