-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.three_floors
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_three_floors
import Definitions.Def_RH_Triangle_Scattering
import Definitions.Def_RH_Thesis_GraphCasimir
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix
open RH.Thesis.GraphCasimir (casimir)

/-- A conjunction of three facts: (i) for every real `t`, `casimir (1/2 + it)` is real with real part `≥ 1/4` and `‖φ(1/2 + it)‖ = 1`; (ii) `τ² + 1/4 = casimir (1/2 + iτ)` for every real `τ`; (iii) for every nonzero `v : Fin 15 → ℝ` orthogonal to `mass167` with `brandt167 v = lam • v`, every `s` with `2·(2^(-s))² - lam·2^(-s) + 1 = 0` has `casimir s` real with real part `≥ 1/4`. -/
@[blueprint "thm:rh-paths-scattering-three-floors"]
theorem three_floors :
    (∀ t : ℝ, (casimir (1 / 2 + t * I)).im = 0 ∧ 1 / 4 ≤ (casimir (1 / 2 + t * I)).re ∧
        ‖phi (1 / 2 + t * I)‖ = 1) ∧
    (∀ τ : ℝ, ((τ ^ 2 + 1 / 4 : ℝ) : ℂ) = casimir (1 / 2 + τ * I)) ∧
    (∀ (v : Fin 15 → ℝ) (lam : ℝ),
      RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
      (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 → ∀ s : ℂ,
      2 * ((2 : ℂ) ^ (-s)) ^ 2 - lam * (2 : ℂ) ^ (-s) + 1 = 0 →
      (casimir s).im = 0 ∧ 1 / 4 ≤ (casimir s).re) := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_three_floors.solution

end

end RH.Paths.Scattering
