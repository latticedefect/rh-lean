-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.GorensteinWalter.psl2_card_formula
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_GorensteinWalter_psl2_card_formula
import Definitions.Def_RH_CFSG_Dickson
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.GorensteinWalter

noncomputable section
open RH.CFSG
open Matrix
open scoped MatrixGroups

/-- The order formula `|PSL₂(K)| = q(q² - 1) / 2` when the finite field
order `q = Nat.card K` is an odd prime power. -/
@[blueprint "thm:rh-cfsg-gorensteinwalter-psl2-card-formula"]
theorem psl2_card_formula
    (K : Type*) [Field K] [Finite K]
    (hodd : IsOddPrimePower (Nat.card K)) :
    Nat.card (PSL2 K) = Nat.card K * (Nat.card K ^ 2 - 1) / 2 := by p2m_exact_reverting @P2MW.S_RH_CFSG_GorensteinWalter_psl2_card_formula.solution

end

end RH.CFSG.GorensteinWalter
