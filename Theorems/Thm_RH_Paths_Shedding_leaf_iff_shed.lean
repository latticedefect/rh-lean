-- GENERATED statement from intake/raw/plans_2026-11-01/paths/Shedding.lean@faa12fc1 (whole file; commit faa12fc1, the shed form of the completed zeta) :: RH.Paths.Shedding.leaf_iff_shed
-- (intake copy intake/raw/plans_2026-11-01/paths/Shedding.lean; laid out at the pin as module Plans.Nov01.Shedding = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Shedding_leaf_iff_shed
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.Shedding

section
open Complex
open RH.Thesis.GraphCasimir (casimir)

/-- ζ has no zero with Re s > 1/2 and s ≠ 1 if and only if casimir s · Λ₀(s) ≠ 1 for all such s. -/
@[blueprint "thm:rh-paths-shedding-leaf-iff-shed"]
theorem leaf_iff_shed :
    (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) ↔
      (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → casimir s * completedRiemannZeta₀ s ≠ 1) := by p2m_exact_reverting @P2MW.S_RH_Paths_Shedding_leaf_iff_shed.solution

end

end RH.Paths.Shedding
