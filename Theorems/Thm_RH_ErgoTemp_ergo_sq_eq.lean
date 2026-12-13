-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean@8bab6a574 (whole file; commit 8bab6a574, plans 2026-11-22/hecke touch: ErgoTemp) :: RH.ErgoTemp.ergo_sq_eq
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean; laid out at the pin as module Plans.Nov22.ErgoTemp = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoTemp_ergo_sq_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.ErgoTemp

section
open RH.TouchStep RH.KerrComplexTime

/-- **The ergosurfaces at a Hecke value**: `M² − a² (λ/(2√p))² = ((p + 1)² − λ²)/16` for the prime's hole. -/
@[blueprint "thm:rh-ergotemp-ergo-sq-eq"]
theorem ergo_sq_eq {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 * (lam / (2 * Real.sqrt p)) ^ 2 = ((p + 1) ^ 2 - lam ^ 2) / 16 := by p2m_exact_reverting @P2MW.S_RH_ErgoTemp_ergo_sq_eq.solution

end

end RH.ErgoTemp
