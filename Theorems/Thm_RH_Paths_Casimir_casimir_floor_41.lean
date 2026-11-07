-- GENERATED statement from intake/raw/plans_2026-11-01/paths/Casimir.lean@90aab53f (whole file; commit 90aab53f, Casimir floor, rh_iff_casimir_floor) :: RH.Paths.Casimir.casimir_floor_41
-- (intake copy intake/raw/plans_2026-11-01/paths/Casimir.lean; laid out at the pin as module Plans.Nov01.PathsCasimir = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Casimir_casimir_floor_41
import Definitions.Def_RH_Thesis_Cert41
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic

namespace RH.Paths.Casimir

section
open Complex Filter Matrix
open RH.Thesis.GraphCasimir (casimir)

/-- If v is a nonzero mass-orthogonal eigenvector of the level-41 Brandt matrix with eigenvalue lam, and s satisfies 2(2^{-s})² - lam·2^{-s} + 1 = 0, then casimir s is real and at least 1/4. Proof path: rh_iff_casimir_ge_quarter (RH is equivalent to every nontrivial zeta zero having real Casimir value at least 1/4) — the Casimir lower bound for every Ihara root of a photon-free eigenvalue of the graphs B2(167) and B2(41). -/
@[blueprint "thm:rh-paths-casimir-casimir-floor-41"]
theorem casimir_floor_41 (v : Fin 4 → ℝ) (lam : ℝ)
    (hv : RH.Thesis.Cert41.brandt.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Cert41.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (s : ℂ)
    (hs : 2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0) :
    (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re := by p2m_exact_reverting @P2MW.S_RH_Paths_Casimir_casimir_floor_41.solution

end

end RH.Paths.Casimir
