-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.hasSum_pow_mul_cos
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasSum_pow_mul_cos
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- The Poisson series: for `0 ≤ r < 1`, `Σ_{k ≥ 1} r^k cos(kθ) = (r cos θ − r²)/(1 − 2r cos θ + r²)`. -/
@[blueprint "thm:rh-sections-hassum-pow-mul-cos"]
theorem hasSum_pow_mul_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))
      ((r * Real.cos θ - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasSum_pow_mul_cos.solution

end

end RH.Sections
