-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.GorensteinWalter.rootsOfUnity_two_of_char_ne_two
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_GorensteinWalter_rootsOfUnity_two_of_char_ne_two
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.GorensteinWalter

noncomputable section
open Matrix
open scoped MatrixGroups

/-- Over a field of characteristic different from two, the two square roots
of one are exactly `1` and `-1`. -/
@[blueprint "thm:rh-cfsg-gorensteinwalter-rootsofunity-two-of-char-ne-two"]
theorem rootsOfUnity_two_of_char_ne_two
    (K : Type*) [Field K] [Finite K] (hchar : (2 : K) ≠ 0) :
    Nat.card (rootsOfUnity 2 K) = 2 := by p2m_exact_reverting @P2MW.S_RH_CFSG_GorensteinWalter_rootsOfUnity_two_of_char_ne_two.solution

end

end RH.CFSG.GorensteinWalter
