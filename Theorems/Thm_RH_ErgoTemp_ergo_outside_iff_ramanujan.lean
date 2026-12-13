-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean@8bab6a574 (whole file; commit 8bab6a574, plans 2026-11-22/hecke touch: ErgoTemp) :: RH.ErgoTemp.ergo_outside_iff_ramanujan
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean; laid out at the pin as module Plans.Nov22.ErgoTemp = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoTemp_ergo_outside_iff_ramanujan
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.ErgoTemp

section
open RH.TouchStep RH.KerrComplexTime

/-- **Ramanujan is the matter frequency in the ergoregion**: the ergosurface at `c = λ/(2√p)` is at or outside the outer horizon
(`M² − a² c² ≥ M² − a²`) exactly when `λ² ≤ 4p`. -/
@[blueprint "thm:rh-ergotemp-ergo-outside-iff-ramanujan"]
theorem ergo_outside_iff_ramanujan {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 * (lam / (2 * Real.sqrt p)) ^ 2 ≥ ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2
      ↔ lam ^ 2 ≤ 4 * p := by p2m_exact_reverting @P2MW.S_RH_ErgoTemp_ergo_outside_iff_ramanujan.solution

end

end RH.ErgoTemp
