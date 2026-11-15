-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_primeComb
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_primeComb
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

open scoped ArithmeticFunction in
/-- **The prime comb.** For `x > 1` and `L = log x`, the Dirac combination
`D = −Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` has its points in `[0, L]`, so its matrix satisfies `SpecialQ`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for this combination, the kernel shape of the Weil form's
prime term `−2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)` at level `x` (that identification is not part of the statement). -/
@[blueprint "thm:rh-connesvsquad-specialq-primecomb"]
theorem specialQ_primeComb {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ
      (qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k))
      (fun n => deriv (psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
        (fun k => Real.log k)) n)
      (fun n => psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
        (fun k => Real.log k) n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_primeComb.solution

end

end RH.ConnesVSQuad
