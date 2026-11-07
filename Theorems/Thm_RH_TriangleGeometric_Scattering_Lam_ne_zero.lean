-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean@106088ac (whole file; commit 106088ac, canonical Part S: cont_density_split, the Gamma-part and zeta-part of the continuous-spectrum density) :: RH.Plans.TriangleGeometric.Scattering.Lam_ne_zero
-- (intake copy intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean; laid out at the pin as module Plans.Nov03.TriangleGeometricScattering = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleGeometric_Scattering_Lam_ne_zero
import Definitions.Def_RH_Triangle_TriangleGeometricScattering
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.TriangleGeometric.Scattering

section
open Complex
open scoped ComplexConjugate Real

/-- If Re s ≥ 1, then Lam s ≠ 0. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the logarithmic derivatives of Λ and φ at 1/2+ir and the Gamma/zeta split of the continuous-spectrum density of PSL2(Z). -/
@[blueprint "thm:rh-trianglegeometric-scattering-lam-ne-zero"]
lemma Lam_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : Lam s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_TriangleGeometric_Scattering_Lam_ne_zero.solution

end

end RH.TriangleGeometric.Scattering
