-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_weilKernel
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_weilKernel
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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
/-- **The Weil kernel at level `x`.** For `x > 1` and `L = log x`, the sum of the archimedean pairing, the pole
density `2 cosh(y/2)` and the prime comb `−Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` gives a matrix satisfying
`SpecialQ`. On the path: the `SpecialQ` hypothesis of `theorem_6_1` for the kernel shape of the whole Weil form at
level `x` (that identification is not part of the statement). -/
@[blueprint "thm:rh-connesvsquad-specialq-weilkernel"]
theorem specialQ_weilKernel {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ
      (fun m n => qArch (Real.log x) m n +
        (qDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) m n +
          qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) m n))
      (fun n => deriv (psiArch (Real.log x)) n +
        (deriv (psiDensity (Real.log x) fun y => 2 * Real.cosh (y / 2)) n +
          deriv (psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
            (fun k => Real.log k)) n))
      (fun n => psiArch (Real.log x) n +
        (psiDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) n +
          psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
            (fun k => Real.log k) n)) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_weilKernel.solution

end

end RH.ConnesVSQuad
