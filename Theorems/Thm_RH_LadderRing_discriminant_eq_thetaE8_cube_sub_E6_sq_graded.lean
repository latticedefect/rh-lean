-- GENERATED statement from intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean@31bb9dd9 (whole file; commit 31bb9dd9, the E8 ladder ring: Delta from Theta_E8 and E6) :: RH.LadderRing.discriminant_eq_thetaE8_cube_sub_E6_sq_graded
-- (intake copy intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean; laid out at the pin as module Plans.Nov03.LadderRing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LadderRing_discriminant_eq_thetaE8_cube_sub_E6_sq_graded
import Definitions.Def_RH_DLadder
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

open RH.DLadder in
/-- In the graded ring of level-one modular forms, the weight-12 discriminant Δ equals (1/1728) times (Θ_{E₈} = thetaE8MF, weight 4, cubed minus the weight-6 Eisenstein series E₆ squared). -/
@[blueprint "thm:rh-ladderring-discriminant-eq-thetae8-cube-sub-e6-sq-graded"]
theorem discriminant_eq_thetaE8_cube_sub_E6_sq_graded :
    DirectSum.of (ModularForm 𝒮ℒ) 12 CuspForm.discriminant =
      (1 / 1728 : ℂ) • (.of (ModularForm 𝒮ℒ) 4 thetaE8MF ^ 3 - .of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ 2) := by p2m_exact_reverting @P2MW.S_RH_LadderRing_discriminant_eq_thetaE8_cube_sub_E6_sq_graded.solution

end

end RH.LadderRing
