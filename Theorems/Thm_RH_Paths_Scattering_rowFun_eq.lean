-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.rowFun_eq
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_rowFun_eq
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- For y > 0, rowFun s y m u = y^s · (u² + (m y)²)^(-s). -/
@[blueprint "thm:rh-paths-scattering-rowfun-eq"]
theorem rowFun_eq {s : ℂ} {y : ℝ} (hy : 0 < y) (m u : ℝ) :
    rowFun s y m u = (y : ℂ) ^ s * (((u ^ 2 + (m * y) ^ 2 : ℝ)) : ℂ) ^ (-s) := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_rowFun_eq.solution

end

end RH.Paths.Scattering
