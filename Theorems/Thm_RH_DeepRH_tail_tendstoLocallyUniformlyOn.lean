-- GENERATED statement from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: RH.DeepRH.tail_tendstoLocallyUniformlyOn
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean; laid out at the pin as module Plans.Oct31.DeepRHPrime = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DeepRH_tail_tendstoLocallyUniformlyOn
import Definitions.Def_RH_DeepRH_PrimeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.DeepRH

open Complex Filter Topology MeasureTheory Set
open Complex Filter Topology

/-- The prime-power tail converges locally uniformly on `Re s > 1/2` (unconditional). -/
@[blueprint "thm:rh-deeprh-tail-tendstolocallyuniformlyon"]
theorem tail_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun N s => ∑ n ∈ Finset.range N, tailTerm n s)
      (fun s => ∑' n, tailTerm n s) atTop {s : ℂ | 1 / 2 < s.re} := by p2m_exact_reverting @P2MW.S_RH_DeepRH_tail_tendstoLocallyUniformlyOn.solution

end RH.DeepRH
