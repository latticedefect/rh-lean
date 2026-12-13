-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean@ef42afd33 (whole file; commit ef42afd33, plans 2026-11-19/flt ramanujan: FLTRamanujanLevels) :: RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean; laid out at the pin as module Plans.Nov19.FLTRamanujanLevels = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_Levels_lam_sq_le_of_ramanujan
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

namespace RH.FLTRamanujan.Levels

section
open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

/-- An eigenvector `v ≠ 0`, mass-orthogonal to the constants, of a Ramanujan half-step family's count matrix has
eigenvalue `λ` with `λ² ≤ 4q`. On the proof path: the site bound `λ²/2 ≤ 4` at `q = 2`. -/
@[blueprint "thm:rh-fltramanujan-levels-lam-sq-le-of-ramanujan"]
theorem lam_sq_le_of_ramanujan {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hram : F.Ramanujan)
    (v : ι → ℝ) (lam : ℝ) (hv : ∀ a, ∑ b, (F.count a b : ℝ) * v b = lam * v a)
    (hperp : ∑ a, F.mass a * v a = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 4 * F.q := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_Levels_lam_sq_le_of_ramanujan.solution

end

end RH.FLTRamanujan.Levels
