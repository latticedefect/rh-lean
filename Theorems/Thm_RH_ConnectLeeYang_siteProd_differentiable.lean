-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors) :: RH.ConnectLeeYang.siteProd_differentiable
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean; laid out at the pin as module Plans.Nov01.Ruelle.RealZeroDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_siteProd_differentiable
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-- `siteProd F c`, the product of `1 - c i z + z^2` over `i ∈ F`, is entire. Proof path: rh_of_siteProd_approximants (locally uniform convergence of squeezed site products to xiLine implies RH) — siteProd is entire. -/
@[blueprint "thm:rh-connectleeyang-siteprod-differentiable"]
theorem siteProd_differentiable {ι : Type*} (F : Finset ι) (c : ι → ℝ) :
    Differentiable ℂ (siteProd F c) := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_siteProd_differentiable.solution

end

end RH.ConnectLeeYang
