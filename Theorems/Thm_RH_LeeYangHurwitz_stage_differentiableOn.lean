-- GENERATED statement from intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean@be2d7c2 (namespace RH.LeeYangHurwitz) :: RH.LeeYangHurwitz.stage_differentiableOn
-- (intake copy intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean; laid out at the pin as module Plans.Oct31.LeeYangHurwitz = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangHurwitz_stage_differentiableOn
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LeeYangHurwitz

open Filter RH.PhotonRenorm

@[blueprint "thm:rh-leeyanghurwitz-stage-differentiableon"]
theorem stage_differentiableOn (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) (N : ℕ) :
    DifferentiableOn ℂ (stage a N) {s : ℂ | 1 / 2 < s.re} := by p2m_exact_reverting @P2MW.S_RH_LeeYangHurwitz_stage_differentiableOn.solution

end RH.LeeYangHurwitz
