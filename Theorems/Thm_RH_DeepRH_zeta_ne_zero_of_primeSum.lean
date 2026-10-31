-- GENERATED statement from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: RH.DeepRH.zeta_ne_zero_of_primeSum
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean; laid out at the pin as module Plans.Oct31.DeepRHPrime = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DeepRH_zeta_ne_zero_of_primeSum
import Definitions.Def_RH_DeepRH_PoleCorrection
import Definitions.Def_RH_DeepRH_PrimeSum
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.DeepRH

open Complex Filter Topology MeasureTheory Set
open Complex Filter Topology

/-- **The leaf from the prime sum.** If `Σ_{p<N} p^{−s} − E_N(s)` converges locally uniformly on `Re s > 1/2`
(`E_N` the pole correction of `ZetaPoleDoor`), then `ζ(s) ≠ 0` for every `Re s > 1/2`. -/
@[blueprint "thm:rh-deeprh-zeta-ne-zero-of-primesum"]
theorem zeta_ne_zero_of_primeSum (D : ℂ → ℂ)
    (hD : TendstoLocallyUniformlyOn (fun N s => primeSum N s - RH.DeepRH.EN N s) D atTop
      {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_DeepRH_zeta_ne_zero_of_primeSum.solution

end RH.DeepRH
