-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.summable_eisensteinE
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_summable_eisensteinE
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- For Re s > 1 and z in the upper half plane, v ↦ eisSummandS s z v is summable over the coprime pairs gammaSet 1 1 0. -/
@[blueprint "thm:rh-paths-scattering-summable-eisensteine"]
theorem summable_eisensteinE {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 => eisSummandS s z v := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_summable_eisensteinE.solution

end

end RH.Paths.Scattering
