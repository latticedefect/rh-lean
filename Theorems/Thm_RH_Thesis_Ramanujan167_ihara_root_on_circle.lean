-- GENERATED statement from intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean@c713dab (whole file; namespace RH.Thesis.Ramanujan167) :: RH.Thesis.Ramanujan167.ihara_root_on_circle
-- (intake copy intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean; laid out at the pin as module Plans.Nov01.Ramanujan167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ramanujan167_ihara_root_on_circle
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.Ramanujan167

section
open Matrix

/-- The Ihara factor `2u² − λu + 1` of an eigenvalue with `λ² ≤ 8` has all its roots on `‖u‖² = 1/2`. -/
@[blueprint "thm:thesis-ramanujan167-ihara-root-on-circle"]
theorem ihara_root_on_circle (lam : ℝ) (hlam : lam ^ 2 ≤ 8) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ramanujan167_ihara_root_on_circle.solution

end

end RH.Thesis.Ramanujan167
