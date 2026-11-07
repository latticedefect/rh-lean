-- GENERATED statement from intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean@106088ac (whole file; commit 106088ac, canonical Part S: cont_density_split, the Gamma-part and zeta-part of the continuous-spectrum density) :: RH.Plans.TriangleGeometric.Scattering.logDeriv_Lam_digamma
-- (intake copy intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean; laid out at the pin as module Plans.Nov03.TriangleGeometricScattering = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TriangleGeometric_Scattering_logDeriv_Lam_digamma
import Definitions.Def_RH_Triangle_TriangleGeometricScattering
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.TriangleGeometric.Scattering

section
open Complex
open scoped ComplexConjugate Real

/-- If Re s ≥ 1 and s ≠ 1, then logDeriv Lam s = -(1/2) log π + (1/2) ψ(s/2) + logDeriv riemannZeta s, where ψ is the digamma function. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the logarithmic derivatives of Λ and φ at 1/2+ir and the Gamma/zeta split of the continuous-spectrum density of PSL2(Z). -/
@[blueprint "thm:rh-trianglegeometric-scattering-logderiv-lam-digamma"]
theorem logDeriv_Lam_digamma {s : ℂ} (hs : 1 ≤ s.re) (h1 : s ≠ 1) :
    logDeriv Lam s = -(1 / 2) * (Real.log π : ℂ) + (1 / 2) * Complex.digamma (s / 2)
      + logDeriv riemannZeta s := by p2m_exact_reverting @P2MW.S_RH_TriangleGeometric_Scattering_logDeriv_Lam_digamma.solution

end

end RH.TriangleGeometric.Scattering
