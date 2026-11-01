-- GENERATED statement from intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean@c713dab (whole file; namespace RH.Thesis.Ramanujan167) :: RH.Thesis.Ramanujan167.brandt167_ihara_rh
-- (intake copy intake/raw/plans_2026-11-01/ramanujan167/Ramanujan167.lean; laid out at the pin as module Plans.Nov01.Ramanujan167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ramanujan167_brandt167_ihara_rh
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.Ramanujan167

section
open Matrix

/-- **RH for the Ihara zeta of the 167 graph.** Every Ihara root of a photon-free eigenvalue is on the critical circle. -/
@[blueprint "thm:thesis-ramanujan167-brandt167-ihara-rh"]
theorem brandt167_ihara_rh (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ramanujan167_brandt167_ihara_rh.solution

end

end RH.Thesis.Ramanujan167
