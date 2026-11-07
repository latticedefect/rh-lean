-- GENERATED statement from intake/raw/plans_2026-11-01/paths/Casimir.lean@90aab53f (whole file; commit 90aab53f, Casimir floor, rh_iff_casimir_floor) :: RH.Paths.Casimir.rh_iff_casimir_floor
-- (intake copy intake/raw/plans_2026-11-01/paths/Casimir.lean; laid out at the pin as module Plans.Nov01.PathsCasimir = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Casimir_rh_iff_casimir_floor
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic

namespace RH.Paths.Casimir

section
open Complex Filter Matrix
open RH.Thesis.GraphCasimir (casimir)

/-- `RiemannHypothesis` holds iff every nontrivial zero `s ≠ 1` of `riemannZeta` has `(casimir s).im = 0` and `1/4 ≤ (casimir s).re`. Proof path: rh_iff_casimir_ge_quarter (RH is equivalent to every nontrivial zeta zero having real Casimir value at least 1/4) — the same equivalence stated over the zero set of the Riemann zeta function. -/
@[blueprint "thm:rh-paths-casimir-rh-iff-casimir-floor"]
theorem rh_iff_casimir_floor : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re := by p2m_exact_reverting @P2MW.S_RH_Paths_Casimir_rh_iff_casimir_floor.solution

end

end RH.Paths.Casimir
