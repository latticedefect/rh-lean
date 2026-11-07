-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.lap_mulVec_apply
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_lap_mulVec_apply
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The i-th coordinate of the Laplacian applied to v is μ vᵢ/mᵢ minus the sum of Bᵢⱼ vⱼ/mⱼ. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the formula for the Laplacian applied to a vector. -/
@[blueprint "thm:rh-fillm8-deg501-lap-mulvec-apply"]
theorem lap_mulVec_apply (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    (lap m μ B *ᵥ v) i = μ * (v i / m i) - ∑ j, B i j * (v j / m j) := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_lap_mulVec_apply.solution

end

end RH.FillM8.Deg501
