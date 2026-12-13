-- GENERATED definitions from intake/raw/plans_2026-11-19/flt_ramanujan/FLTWidthInputs/AlgebraicCurve_Divisor_correspondence_single.lean@87d2d1783 (whole file; commit 87d2d1783, plans 2026-11-19/flt ramanujan: AlgebraicCurve_Divisor_correspondence_single) :: RHIntake.FLTInputs.AlgebraicCurve_Divisor_correspondence_single
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTWidthInputs/AlgebraicCurve_Divisor_correspondence_single.lean; laid out at the pin as module Plans.Nov19.FLTWidthInputs.AlgebraicCurve_Divisor_correspondence_single = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.FunLike.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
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
import Vendor.FLT.Definitions.Def_AlgebraicCurve_Correspondence
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

section
open AlgebraicCurve AlgebraicCurve.SemilinearAut

open AlgebraicCurve AlgebraicCurve.Divisor in
/-- The statement of `AlgebraicCurve.Divisor.correspondence_single` as a proposition: its binders, then its conclusion, as the theorem states them. On the proof path: the correspondence on a point, which reads the supersingular Hecke matrix as the correspondence. -/
def RHIntake.FLTInputs.AlgebraicCurve_Divisor_correspondence_single : Prop :=
  ∀ {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (v : Place K F) (n : ℤ),
  Divisor.correspondence φ ψ hφ hψ (Finsupp.single v n) = ∑ w ∈ Place.fiberAlong φ hφ v, Finsupp.single (w.restrictAlong ψ hψ) (n * (w.ramificationIndexAlong φ : ℤ) * (w.inertiaDegAlong ψ hψ : ℤ))

end
