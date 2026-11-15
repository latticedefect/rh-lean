-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_dirac
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_dirac
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- **Proposition 4.1 for `D = Σ_k w_k δ_{y_k}`.** For a finite real combination of Dirac masses at points
`y_k ∈ [0, L]`, the matrix of the form satisfies `SpecialQ` with `b n = ψ(n)` and `a n = ψ'(n)`.
This discharges the `SpecialQ` hypothesis of `theorem_6_1` for such kernels, the prime part of the Weil
kernel among them. -/
@[blueprint "thm:rh-connesvsquad-specialq-dirac"]
theorem specialQ_dirac {ι : Type*} {L : ℝ} (hL : 0 < L) (s : Finset ι) (w y : ι → ℝ)
    (hy : ∀ k ∈ s, y k ∈ Set.Icc 0 L) :
    RH.ConnesVS.SpecialQ (qDirac L s w y) (fun n => deriv (psiDiracComb L s w y) n)
      (fun n => psiDiracComb L s w y n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_dirac.solution

end

end RH.ConnesVSQuad
