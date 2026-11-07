-- GENERATED statement from intake/raw/plans_2026-11-01/scattering/Scattering.lean@a36218d5 (lines 1-1040, 1050-1212, 1224-1226; commit a36218d5, zeta zeros as resonances of the modular surface: phi, rh_iff_resonances_quarter, eisensteinE_constantTerm, Lax-Phillips equivalences (hypLap_eisensteinE and laxPhillips_modular_exists, the two open declarations, are cut)) :: RH.Paths.Scattering.tendsto_phi_half
-- (intake copy intake/raw/plans_2026-11-01/scattering/Scattering.lean; laid out at the pin as module Plans.Nov01.Scattering = config preamble + lines 1-1040, 1050-1212, 1224-1226 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_Scattering_tendsto_phi_half
import Definitions.Def_RH_Triangle_Scattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Paths.Scattering

noncomputable section
open Complex Filter Topology Matrix

/-- `φ(s) → -1` as `s → 1/2` along punctured neighbourhoods of `1/2`. -/
@[blueprint "thm:rh-paths-scattering-tendsto-phi-half"]
theorem tendsto_phi_half : Tendsto phi (𝓝[≠] (1 / 2)) (𝓝 (-1)) := by p2m_exact_reverting @P2MW.S_RH_Paths_Scattering_tendsto_phi_half.solution

end

end RH.Paths.Scattering
