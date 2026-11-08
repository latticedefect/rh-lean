import ActualRank
import CompactEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace DesertOctavian.V167
open V133

/-- A finite list of true incidence consequences in the original pair domain. -/
abbrev IncidenceSpace := VecR × (ℝ × (ℝ × (VecR × (Fin 8 → VecR))))

/-- Field multiplier after a fixed real linear operator; actual use is F=tau A⁻¹. -/
noncomputable def incidenceAction (F : VecR →ₗ[ℝ] VecR) (a x : VecR) : VecR :=
  fieldMul a (F x)

/-- The actual factorization defect, linear separately in a and u. -/
noncomputable def incidenceFactorDefect (F : VecR →ₗ[ℝ] VecR) (a u x : VecR) : VecR :=
  incidenceAction F a (star (octConj u) x) -
    star (incidenceAction F a (octConj u)) x

/-- Variation of V164's forced multiplier, retaining the literal product order. -/
noncomputable def multiplierVariation (b : VecR) (p h : V164.PairR) : VecR :=
  star h.2 (star p.1 (V151.normalizedOuterLinear b (coordinateBasis 0))) +
    star p.2 (star h.1 (V151.normalizedOuterLinear b (coordinateBasis 0)))

/-- R is a fixed linear admission detector. It never changes the counted domain. -/
noncomputable def incidenceResidual (b : VecR) (F R : VecR →ₗ[ℝ] VecR)
    (p : V164.PairR) : IncidenceSpace :=
  let a := V164.forcedMultiplier b p
  (R a, normSq a - 1, normSq p.1 - 1,
    p.2 - incidenceAction F a (octConj p.1),
    fun r => incidenceFactorDefect F a p.1 (coordinateBasis r))

/-- Explicit first variation; its status as the strict derivative is proved separately. -/
noncomputable def incidenceVariation (b : VecR) (F R : VecR →ₗ[ℝ] VecR)
    (p h : V164.PairR) : IncidenceSpace :=
  let a := V164.forcedMultiplier b p
  let da := multiplierVariation b p h
  (R da, 2 * weightedInner a da, 2 * weightedInner p.1 h.1,
    h.2 - incidenceAction F da (octConj p.1) - incidenceAction F a (octConj h.1),
    fun r => incidenceFactorDefect F da p.1 (coordinateBasis r) +
      incidenceFactorDefect F a h.1 (coordinateBasis r))

end DesertOctavian.V167
