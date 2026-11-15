-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.esym_primeDiag
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_esym_primeDiag
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_U63_NewtonBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- **The Grassmann terms by degree** for the primes: `e_k(W) = Σ_{T ⊆ S, #T = k} ∏_{p ∈ T} p^{−s}`, the part of the
signed sum over subsets (the expansion `grass` is defined by) with `k` primes. -/
@[blueprint "thm:rh-sections-esym-primediag"]
theorem esym_primeDiag (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    RH.WalkCounts.esym (primeDiag S s) k = ∑ T ∈ powersetCard k S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s) := by p2m_exact_reverting @P2MW.S_RH_Sections_esym_primeDiag.solution

end

end RH.Sections
