-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.Ex_loops
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_Ex_loops
import Definitions.Def_U63_SectionsLevel
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
open Matrix Finset Polynomial RH.Thesis RH.Hammer.WeilCohnElkies

/-- **The level kernel as loops, at every level.** For every `x` and `τ`, the Euler-completed kernel is
`Ex x τ = archKernel τ − 2 Σ_{k ≥ 1} Σ_{p ≤ x} log p · p^{−k/2} cos(k τ log p)`: each prime `p ≤ x` and each number of turns
`k` contributes one cosine, at the frequency `k log p` that is the loop's length. -/
@[blueprint "thm:rh-sections-ex-loops"]
theorem Ex_loops (x τ : ℝ) :
    HasSum (fun k : ℕ => ∑ p ∈ primesLe x,
        Real.log p * ((1 / Real.sqrt p) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (τ * Real.log p))))
      ((archKernel τ - Ex x τ) / 2) := by p2m_exact_reverting @P2MW.S_RH_Sections_Ex_loops.solution

end

end RH.Sections
