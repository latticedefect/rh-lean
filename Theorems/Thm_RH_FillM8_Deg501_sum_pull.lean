-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.sum_pull
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_sum_pull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- If each fibre of `a` has `m3`-mass `ψ * m1 j`, then `∑ c, m3 c * G (a c) = ψ * ∑ j, m1 j * G j`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the sum of entries of a pullback. -/
@[blueprint "thm:rh-fillm8-deg501-sum-pull"]
theorem sum_pull {a : κ → ι} {m1 : ι → ℝ} {m3 : κ → ℝ} (ψ : ℝ)
    (hfib : ∀ j, ∑ c ∈ Finset.univ.filter (fun c => a c = j), m3 c = ψ * m1 j) (G : ι → ℝ) :
    ∑ c, m3 c * G (a c) = ψ * ∑ j, m1 j * G j := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_sum_pull.solution

end

end RH.FillM8.Deg501
