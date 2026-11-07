-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.hypLap_constantTerm
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_hypLap_constantTerm
import Definitions.Def_RH_Triangle_Scattering
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix
open RH.Thesis.GraphCasimir (casimir)

/-- For z with Im z > 0, the hyperbolic Laplacian of w ↦ a·(Im w)^s + b·(Im w)^(1-s) at z equals casimir(s) times the same function at z. -/
@[blueprint "thm:rh-paths-scattering-hyplap-constantterm"]
theorem hypLap_constantTerm (s a b : ℂ) {z : ℂ} (hz : 0 < z.im) :
    hypLap (fun w => a * (w.im : ℂ) ^ s + b * (w.im : ℂ) ^ (1 - s)) z =
      casimir s * (a * (z.im : ℂ) ^ s + b * (z.im : ℂ) ^ (1 - s)) := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_hypLap_constantTerm.solution

end

end RH.Paths.Scattering
