-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.realPoly_root
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_realPoly_root
import Definitions.Def_U64_RamanujanFromWeil
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- If every complex root of the monic `P` has norm `√ℓ`, every complex root of `realPoly P ℓ` is real with absolute
value at most `2√ℓ`. On the proof path: it turns Weil's bound for Frobenius into Ramanujan's bound for `T_ℓ`. -/
@[blueprint "thm:rh-fltramanujan-realpoly-root"]
theorem realPoly_root (P : ℤ[X]) (hP : P.Monic) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ)
    (y : ℂ) (hy : ((realPoly P ℓ).map (Int.castRingHom ℂ)).IsRoot y) :
    y.im = 0 ∧ |y.re| ≤ 2 * Real.sqrt ℓ := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_realPoly_root.solution

end

end RH.FLTRamanujan
