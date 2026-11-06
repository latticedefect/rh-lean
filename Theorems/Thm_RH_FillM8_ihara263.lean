-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.ihara263
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_ihara263
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- For `v : Fin 23 → ℝ`, `v ≠ 0`, an eigenvector of `(Matrix.of c263.B).map Int.cast` with eigenvalue `lam` and `c263.mass ⬝ᵥ v = 0`, every complex root `u` of `2 * u ^ 2 - lam * u + 1 = 0` satisfies `‖u‖ ^ 2 = 1 / 2`. Proof path: ramanujan chain — Ihara RH at q=263 -/
@[blueprint "thm:rh-fillm8-ihara263"]
theorem ihara263 (v : Fin 23 → ℝ) (lam : ℝ)
    (hv : (Matrix.of c263.B).map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (c263.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : (2 : ℂ) * u ^ 2 - lam * u + 1 = 0) : ‖u‖ ^ 2 = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_FillM8_ihara263.solution

end

end RH.FillM8
