-- GENERATED definitions from intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean@106088ac (whole file; commit 106088ac, canonical Part S: cont_density_split, the Gamma-part and zeta-part of the continuous-spectrum density) :: RH.Plans.TriangleGeometric.Scattering.Lam, RH.Plans.TriangleGeometric.Scattering.phi
-- (intake copy intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean; laid out at the pin as module Plans.Nov03.TriangleGeometricScattering = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.TriangleGeometric.Scattering

section
open Complex
open scoped ComplexConjugate Real

/-- The completed zeta function `Λ(s)` (Mathlib's `completedRiemannZeta`). -/
noncomputable def Lam (s : ℂ) : ℂ := completedRiemannZeta s

end

end RH.TriangleGeometric.Scattering

namespace RH.TriangleGeometric.Scattering

section
open Complex
open scoped ComplexConjugate Real

/-- The scattering determinant of `PSL₂(ℤ)`: `φ(s) = Λ(2s-1)/Λ(2s)`. -/
noncomputable def phi (s : ℂ) : ℂ := Lam (2 * s - 1) / Lam (2 * s)

end

end RH.TriangleGeometric.Scattering
