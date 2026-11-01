-- GENERATED statement from intake/raw/plans_2026-11-01/connect_leeyang/NoGoXi.lean@ccc75e8 (whole file; namespace RH.ConnectLeeYang) :: RH.ConnectLeeYang.stages_not_tendsto_xi
-- (intake copy intake/raw/plans_2026-11-01/connect_leeyang/NoGoXi.lean; laid out at the pin as module Plans.Nov01.NoGoXi = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectLeeYang_stages_not_tendsto_xi
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectLeeYang

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)
open RH.LeeYangHurwitz

@[blueprint "thm:rh-connectleeyang-stages-not-tendsto-xi"]
theorem stages_not_tendsto_xi (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) :
    ¬ TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) RH.Thesis.Xi.xi Filter.atTop
      {s : ℂ | 1 / 2 < s.re} := by p2m_exact_reverting @P2MW.S_RH_ConnectLeeYang_stages_not_tendsto_xi.solution

end

end RH.ConnectLeeYang
