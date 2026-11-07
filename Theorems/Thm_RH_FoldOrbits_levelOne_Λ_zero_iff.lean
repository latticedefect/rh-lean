-- GENERATED statement from intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean@b2b26efd (whole file; commit b2b26efd, the E8 fold on the lines Re = D/4: rh_of_foldStep, rh_of_rungDefinite, foldStep_iff_rh) :: RH.FoldOrbits.levelOne_Λ_zero_iff
-- (intake copy intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean; laid out at the pin as module Plans.Nov03.FoldOrbits = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldOrbits_levelOne_Λ_zero_iff
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.LFunction

namespace RH.FoldOrbits

section
open Complex
open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup MatrixGroups

/-- Λ(f, rungRefl (2k) s) = 0 iff Λ(f, s) = 0, for a level-one cusp form f of weight k > 0. -/
@[blueprint "thm:rh-foldorbits-levelone-zero-iff"]
theorem levelOne_Λ_zero_iff {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    ModularForm.Λ hk f (rungRefl (2 * (k : ℝ)) s) = 0 ↔ ModularForm.Λ hk f s = 0 := by p2m_exact_reverting @P2MW.S_RH_FoldOrbits_levelOne_Λ_zero_iff.solution

end

end RH.FoldOrbits
