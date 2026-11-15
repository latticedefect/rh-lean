-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.trace_primeDiag_pow
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_trace_primeDiag_pow
import Definitions.Def_U63_GrassmannLoops
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- **The loop sums.** `Tr(W^k) = Σ_{p ∈ S} (p^{−s})^k`: one loop of `k` turns for each prime. -/
@[blueprint "thm:rh-sections-trace-primediag-pow"]
theorem trace_primeDiag_pow (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    trace ((primeDiag S s) ^ k) = ∑ p ∈ S, (((p : ℕ) : ℂ) ^ (-s)) ^ k := by p2m_exact_reverting @P2MW.S_RH_Sections_trace_primeDiag_pow.solution

end

end RH.Sections
