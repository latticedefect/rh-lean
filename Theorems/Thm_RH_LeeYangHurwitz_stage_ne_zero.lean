-- GENERATED statement from intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean@be2d7c2 (namespace RH.LeeYangHurwitz) :: RH.LeeYangHurwitz.stage_ne_zero
-- (intake copy intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean; laid out at the pin as module Plans.Oct31.LeeYangHurwitz = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangHurwitz_stage_ne_zero
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic

namespace RH.LeeYangHurwitz

open Filter RH.PhotonRenorm

@[blueprint "thm:rh-leeyanghurwitz-stage-ne-zero"]
theorem stage_ne_zero (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) (N : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    stage a N s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_LeeYangHurwitz_stage_ne_zero.solution

end RH.LeeYangHurwitz
