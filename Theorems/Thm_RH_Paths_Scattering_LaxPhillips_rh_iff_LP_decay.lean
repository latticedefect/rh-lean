-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.LaxPhillips.rh_iff_LP_decay
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_decay
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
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

/-- Given `L.ModularSpectrum`, `RiemannHypothesis` holds iff every nonzero eigenmode `x` in `K` with `Z t x = exp(μ t) x` for `t ≥ 0` satisfies `‖Z t x‖ ≤ exp(-t/4) ‖x‖` for `t ≥ 0`. -/
@[blueprint "thm:rh-paths-scattering-laxphillips-rh-iff-lp-decay"]
theorem rh_iff_LP_decay (hL : L.ModularSpectrum) :
    RiemannHypothesis ↔ ∀ (μ : ℂ) (x : H), x ∈ L.K → x ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → L.Z t x = Complex.exp (μ * t) • x) →
      ∀ t : ℝ, 0 ≤ t → ‖L.Z t x‖ ≤ Real.exp (-t / 4) * ‖x‖ := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_LaxPhillips_rh_iff_LP_decay.solution

end

end RH.Paths.Scattering.LaxPhillips
