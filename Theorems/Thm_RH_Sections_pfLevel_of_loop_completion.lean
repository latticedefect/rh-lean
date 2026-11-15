-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.pfLevel_of_loop_completion
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_pfLevel_of_loop_completion
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial RH.Thesis RH.Hammer.WeilCohnElkies

/-- **A level from a completion of its loop kernel.** For `x > 1`: frequencies `s_j > log x` with weights `d_j` and a
multiple `c` of the photon kernel such that `archKernel τ − 2 · loopKernel x τ + Σ_j d_j cos(τ s_j) + c · photonK (log x) τ ≥ 0`
for every `τ > 0` give photon-free positivity at level `x`.
Proof path: the certificate door `pfLevel_of_magicP`, with the level's prime side written as its loops. -/
@[blueprint "thm:rh-sections-pflevel-of-loop-completion"]
theorem pfLevel_of_loop_completion {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ) (hs : ∀ j, Real.log x < s j)
    (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * loopKernel x τ
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    RH.Thesis.Transfer.PFLevel x := by p2m_exact_reverting @P2MW.S_RH_Sections_pfLevel_of_loop_completion.solution

end

end RH.Sections
