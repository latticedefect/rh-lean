-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.fibR
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_fibR
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- For every `j`, the sum of `m501 c` over `c` with `deg501 c = j` equals `4 * m167 j` in `ℝ`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the fibre masses over level 167, as real numbers. -/
@[blueprint "thm:rh-fillm8-deg501-fibr"]
theorem fibR : ∀ j, ∑ c ∈ Finset.univ.filter (fun c => deg501 c = j), m501 c = 4 * m167 j := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_fibR.solution

end

end RH.FillM8.Deg501
