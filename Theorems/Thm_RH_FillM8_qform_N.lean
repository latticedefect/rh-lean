-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.qform_N
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_qform_N
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On an eigenvector orthogonal to the mass vector, the form s·M(8 − B²) + m mᵀ evaluates to s(8 − λ²)Σ mᵢvᵢ². Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — on a photon-free eigenvector the N-form equals s(8 − λ²)·Σ m v². -/
@[blueprint "thm:rh-fillm8-qform-n"]
theorem qform_N (s : ℝ) (m : n → ℝ) (B : Matrix n n ℝ) (lam : ℝ) (v : n → ℝ) (hv : B *ᵥ v = lam • v)
    (hperp : m ⬝ᵥ v = 0) :
    v ⬝ᵥ (((s : ℝ) • (diagonal m * ((8 : ℝ) • 1 - B * B)) + vecMulVec m m) *ᵥ v)
      = s * (8 - lam ^ 2) * ∑ i, m i * v i ^ 2 := by p2m_exact_reverting @P2MW.S_RH_FillM8_qform_N.solution

end

end RH.FillM8
