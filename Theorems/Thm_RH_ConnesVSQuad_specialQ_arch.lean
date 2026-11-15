-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_arch
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_arch
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- **Proposition 4.1 for the archimedean pairing.** For `L > 0`, the matrix of
`φ ↦ c_L φ(0) + ½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` (Lévy weight `w`) satisfies `SpecialQ` with `b n = ψ(n)` and
`a n = ψ'(n)` for `ψ(x) = archPair L (y ↦ ψ_y(x))`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for the kernel of the archimedean term of the Weil form,
read through the Lévy form of that term (the identification is not part of the statement). -/
@[blueprint "thm:rh-connesvsquad-specialq-arch"]
theorem specialQ_arch {L : ℝ} (hL : 0 < L) :
    RH.ConnesVS.SpecialQ (qArch L) (fun n => deriv (psiArch L) n) (fun n => psiArch L n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_arch.solution

end

end RH.ConnesVSQuad
