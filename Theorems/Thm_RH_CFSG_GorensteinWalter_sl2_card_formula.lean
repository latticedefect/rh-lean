-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.GorensteinWalter.sl2_card_formula
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_GorensteinWalter_sl2_card_formula
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.GorensteinWalter

noncomputable section
open Matrix
open scoped MatrixGroups

/-- The order formula `|SL₂(K)| = q(q² - 1)` for a finite field of order
`q = Nat.card K`. -/
@[blueprint "thm:rh-cfsg-gorensteinwalter-sl2-card-formula"]
theorem sl2_card_formula (K : Type*) [Field K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by p2m_exact_reverting @P2MW.S_RH_CFSG_GorensteinWalter_sl2_card_formula.solution

end

end RH.CFSG.GorensteinWalter
