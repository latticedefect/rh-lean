-- GENERATED statement from intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean@31bb9dd9 (whole file; commit 31bb9dd9, the E8 ladder ring: Delta from Theta_E8 and E6) :: RH.LadderRing.qExpansion_leech_first_four
-- (intake copy intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean; laid out at the pin as module Plans.Nov03.LadderRing = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LadderRing_qExpansion_leech_first_four
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace RH.LadderRing

noncomputable section
open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass
open Finset.HasAntidiagonal
open scoped Real

/-- The q-expansion coefficients of leechForm in degrees 0, 1, 2, 3 are 1, 0, 196560, 16773120. -/
@[blueprint "thm:rh-ladderring-qexpansion-leech-first-four"]
theorem qExpansion_leech_first_four :
    (qExpansion 1 ⇑leechForm).coeff 0 = 1 ∧ (qExpansion 1 ⇑leechForm).coeff 1 = 0 ∧
    (qExpansion 1 ⇑leechForm).coeff 2 = 196560 ∧ (qExpansion 1 ⇑leechForm).coeff 3 = 16773120 := by p2m_exact_reverting @P2MW.S_RH_LadderRing_qExpansion_leech_first_four.solution

end

end RH.LadderRing
