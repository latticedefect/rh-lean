-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.eulerDet_newton
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_eulerDet_newton
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- **Newton's identities at every finite set of primes**: the Grassmann terms `e_k` and the loop sums satisfy
`(k + 1) e_{k+1} = Σ_{i ≤ k} (−1)^i e_{k−i} Σ_p (p^{−s})^{i+1}`. From `RH.WalkCounts.newton_esym`. -/
@[blueprint "thm:rh-sections-eulerdet-newton"]
theorem eulerDet_newton (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * ∑ T ∈ powersetCard (k + 1) S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s) =
      ∑ i ∈ range (k + 1), (-1) ^ i * (∑ T ∈ powersetCard (k - i) S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s)) *
        ∑ p ∈ S, (((p : ℕ) : ℂ) ^ (-s)) ^ (i + 1) := by p2m_exact_reverting @P2MW.S_RH_Sections_eulerDet_newton.solution

end

end RH.Sections
