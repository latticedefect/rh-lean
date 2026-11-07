-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.LaxPhillips.rh_iff_LP_vertical
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_vertical
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

namespace RH.Paths.Scattering.LaxPhillips

noncomputable section
open Complex Filter Topology Matrix
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillips H)

/-- Given `L.ModularSpectrum`, `RiemannHypothesis` holds iff every eigenvalue `μ` of the Lax-Phillips generator has `Re μ = -1/4`. -/
@[blueprint "thm:rh-paths-scattering-laxphillips-rh-iff-lp-vertical"]
theorem rh_iff_LP_vertical (hL : L.ModularSpectrum) :
    RiemannHypothesis ↔ ∀ μ : ℂ, L.IsEigen μ → μ.re = -1 / 4 := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_vertical.solution

end

end RH.Paths.Scattering.LaxPhillips
