-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.Ex_eq_archKernel_sub_loopKernel
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_Ex_eq_archKernel_sub_loopKernel
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial RH.Thesis RH.Hammer.WeilCohnElkies

/-- The level kernel is the archimedean kernel minus twice the loop kernel, at every level. -/
@[blueprint "thm:rh-sections-ex-eq-archkernel-sub-loopkernel"]
theorem Ex_eq_archKernel_sub_loopKernel (x τ : ℝ) : Ex x τ = archKernel τ - 2 * loopKernel x τ := by p2m_exact_reverting @P2MW.S_RH_Sections_Ex_eq_archKernel_sub_loopKernel.solution

end

end RH.Sections
