-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.zeta_zero_strip
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_zeta_zero_strip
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

/-- Every zero ρ of ζ that is not of the form -2(n+1) and is not 1 has 0 < Re ρ < 1. -/
@[blueprint "thm:rh-paths-scattering-zeta-zero-strip"]
theorem zeta_zero_strip {ρ : ℂ} (hζ : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1))
    (h1 : ρ ≠ 1) : 0 < ρ.re ∧ ρ.re < 1 := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_zeta_zero_strip.solution

end

end RH.Paths.Scattering
