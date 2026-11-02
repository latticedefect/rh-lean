-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.Band.hle_band
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_Band_hle_band
import Definitions.Def_RH_ArchEnclosure
import Definitions.Def_RH_BandHM
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure.Band

section
open RH.Thesis Filter Topology
open ArithmeticFunction RH.BandHM

/-- **`hle` of `BandHM.hM_of_minorant`**: `ℓ τ ≤ collapsedMultiplier x₀ τ − farFloor x₀ T₀` on `(0, T₀]`. -/
@[blueprint "thm:rh-archenclosure-band-hle-band"]
theorem hle_band (τ : ℝ) (hτ : τ ∈ Set.Ioc (0 : ℝ) T₀) :
    ell τ ≤ collapsedMultiplier x₀ τ - farFloor x₀ T₀ := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_Band_hle_band.solution

end

end RH.ArchEnclosure.Band
