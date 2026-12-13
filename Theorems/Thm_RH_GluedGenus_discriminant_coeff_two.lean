-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.discriminant_coeff_two
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_discriminant_coeff_two
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

namespace RH.GluedGenus

section
open Finset

open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass in
/-- **`τ(2) = −24` from Mathlib's `Δ`.** The `q²`-coefficient of `ModularForm.discriminant` is `−24`
(`RH.LadderRing.qExpansion_discriminant_coeff_tau`, `RH.LadderRing.tau_values`). On the proof path it is the matter's
`Δ`-input at `p = 2`. -/
@[blueprint "thm:rh-gluedgenus-discriminant-coeff-two"]
theorem discriminant_coeff_two :
    (qExpansion 1 ModularForm.discriminant).coeff 2 = (-24 : ℂ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_discriminant_coeff_two.solution

end

end RH.GluedGenus
