-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.FreeItems.logDeriv_F_conductor as RH.FreeItems.logDeriv_F_conductor (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_FreeItems_logDeriv_F_conductor
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace RH.DigammaSeries

open Filter Topology Finset Nat Complex

/-! ## Elementary helper lemmas -/

/-! ## The complex logarithmic Gamma sequence -/

/-! ## The series on the right half-plane -/

end RH.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace RH

noncomputable section

namespace FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

section Conductor
open Filter Topology Complex
open scoped Real
open CMStrip CMWindow Theta

variable {T : StripTarget}

/-- **The conductor term of the η level's explicit formula.** On `Re s < −1/2`, with `N₀` the first nonzero dual
index (`q/N₀ ≈ |D|`), the logarithmic derivative of the level's evolution `F` is
`−log((q/N₀)/4π²) − ψ(2−s) − ψ(s) − (log-derivative of 1 + R(·))(2−s)`, `ψ = Γ'/Γ = logDeriv Γ`.
The hypothesis `hRd` (differentiability of the tail factor `1 + R` at `2−s`) holds for `Re s < −1/2` because
`R(w) = Σ_{n>N₀} (D n/D N₀)(n/N₀)^{−w}` is an absolutely convergent Dirichlet series for `Re w > 5/2`
(`summable_dual_LSeries`); it is stated here as a hypothesis rather than proved. -/
@[blueprint "thm:freeitems-logderiv-f-conductor"]
theorem logDeriv_F_conductor (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hD : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.F s =
      -Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) - logDeriv Complex.Gamma (2 - s)
        - logDeriv Complex.Gamma s - logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by p2m_exact_reverting @P2MW.S_RH_FreeItems_logDeriv_F_conductor.solution

end Conductor

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

end FreeItems

end

end RH
