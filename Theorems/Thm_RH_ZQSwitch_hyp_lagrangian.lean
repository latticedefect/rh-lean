-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.hyp_lagrangian
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_hyp_lagrangian
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace RH.ZQSwitch

section

/-- Over a field with `2 ≠ 0`, a subspace `U` of the hyperbolic plane equal to its own orthogonal (`U = U⊥` for `hypB`) is one of the two axes, `span {(1, 0)}` or `span {(0, 1)}`. -/
@[blueprint "thm:rh-zqswitch-hyp-lagrangian"]
theorem hyp_lagrangian {K : Type*} [Field K] [NeZero (2:K)] (U : Submodule K (K × K))
    (hU : ∀ v, v ∈ U ↔ ∀ u ∈ U, hypB u v = 0) :
    U = Submodule.span K {((1:K), (0:K))} ∨ U = Submodule.span K {((0:K), (1:K))} := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_hyp_lagrangian.solution

end

end RH.ZQSwitch
