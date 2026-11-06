-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives) :: RH.WLevel.weight_eq_of_hecke
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean; laid out at the pin as module Plans.Nov05.WLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WLevel_weight_eq_of_hecke
import Definitions.Def_RH_Tower_WLevel
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- If a linear map e between two WLevels sends the photon to the photon and intertwines T p on the photon at a prime p in both prime sets, then weight - 1 agrees (natural-number subtraction) for the two levels. Proof path: door RH.CascadeBridge.rh_of_cascadeBridge [A: tower levels + transition maps] — Hecke compatibility of a photon-preserving map forces equal weights (negative result: e_T cannot hold between rungs of different weights at a shared prime) -/
@[blueprint "thm:rh-wlevel-weight-eq-of-hecke"]
theorem weight_eq_of_hecke (L L' : WLevel) (e : L.V →ₗ[ℝ] L'.V) (he : e L.H = L'.H) {p : ℕ}
    (hp : p ∈ L.primes) (hp' : p ∈ L'.primes) (hT : e (L.T p L.H) = L'.T p (e L.H)) :
    L.weight - 1 = L'.weight - 1 := by p2m_exact_reverting @P2MW.S_RH_WLevel_weight_eq_of_hecke.solution

end

end RH.WLevel
