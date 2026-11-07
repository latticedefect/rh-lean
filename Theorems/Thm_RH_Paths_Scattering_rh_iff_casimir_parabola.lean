-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.rh_iff_casimir_parabola
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_rh_iff_casimir_parabola
import Definitions.Def_RH_Triangle_Scattering
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix
open RH.Thesis.GraphCasimir (casimir)

/-- `RiemannHypothesis` holds iff for every `s` with `0 < Re s < 1/2` at which `φ` has a pole, `Re casimir(s) = 3/16 + 4 (Im casimir(s))²`. -/
@[blueprint "thm:rh-paths-scattering-rh-iff-casimir-parabola"]
theorem rh_iff_casimir_parabola :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → IsPole phi s →
      (casimir s).re = 3 / 16 + 4 * (casimir s).im ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_rh_iff_casimir_parabola.solution

end

end RH.Paths.Scattering
