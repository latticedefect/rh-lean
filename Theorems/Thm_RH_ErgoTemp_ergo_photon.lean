-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean@8bab6a574 (whole file; commit 8bab6a574, plans 2026-11-22/hecke touch: ErgoTemp) :: RH.ErgoTemp.ergo_photon
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean; laid out at the pin as module Plans.Nov22.ErgoTemp = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ErgoTemp_ergo_photon
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.ErgoTemp

section
open RH.TouchStep RH.KerrComplexTime

/-- **At the photon the ergosurfaces meet**: `λ = p + 1` gives `M² − a² c² = 0`. -/
@[blueprint "thm:rh-ergotemp-ergo-photon"]
theorem ergo_photon {p : ℝ} (hp : 0 < p) :
    ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 * ((p + 1) / (2 * Real.sqrt p)) ^ 2 = 0 := by p2m_exact_reverting @P2MW.S_RH_ErgoTemp_ergo_photon.solution

end

end RH.ErgoTemp
