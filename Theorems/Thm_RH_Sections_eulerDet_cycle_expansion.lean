-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.eulerDet_cycle_expansion
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_eulerDet_cycle_expansion
import Definitions.Def_U63_GrassmannLoops
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- **The cycle expansion at every finite set of primes.** With `P = det(1 − X W)`, whose value at `1` is the Grassmann
determinant's multiplier (`eulerDet_eq_eval`), and the loop sums `Σ_p (p^{−s})^k`: `P′ + P · Σ_{j < N} (Σ_p (p^{−s})^{j+1}) X^j`
is divisible by `X^N`, for every `N`. From `RH.IharaKM.charpolyRev_logDeriv`. -/
@[blueprint "thm:rh-sections-eulerdet-cycle-expansion"]
theorem eulerDet_cycle_expansion (S : Finset ℕ) (s : ℂ) (N : ℕ) :
    ∃ Q : ℂ[X], derivative (primeDiag S s).charpolyRev +
      (primeDiag S s).charpolyRev * ∑ j ∈ range N, C (∑ p ∈ S, (((p : ℕ) : ℂ) ^ (-s)) ^ (j + 1)) * (X : ℂ[X]) ^ j =
        (X : ℂ[X]) ^ N * Q := by p2m_exact_reverting @P2MW.S_RH_Sections_eulerDet_cycle_expansion.solution

end

end RH.Sections
