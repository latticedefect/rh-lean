-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives) :: RH.WLevel.e8_level167_not_hecke
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean; laid out at the pin as module Plans.Nov05.WLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WLevel_e8_level167_not_hecke
import Definitions.Def_RH_Tower_WLevel
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- No linear map from the E8 model e8Rung to the level-167 model level167W that sends photon to photon intertwines T 2 on the photon (eigenvalue weight 4 versus weight 2 at p = 2), via weight_eq_of_hecke. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — a photon-preserving transition map between levels of different weights (E8 to D16+, E8 to level 167) is not Hecke-compatible at p=2. -/
@[blueprint "thm:rh-wlevel-e8-level167-not-hecke"]
theorem e8_level167_not_hecke (e : e8Rung.V →ₗ[ℝ] level167W.V) (he : e e8Rung.H = level167W.H) :
    e (e8Rung.T 2 e8Rung.H) ≠ level167W.T 2 (e e8Rung.H) := by p2m_exact_reverting @P2MW.S_RH_WLevel_e8_level167_not_hecke.solution

end

end RH.WLevel
