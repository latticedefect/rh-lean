-- GENERATED statement from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.Band.ell_enclosure
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ArchEnclosure_Band_ell_enclosure
import Definitions.Def_RH_ArchEnclosure
import Definitions.Def_RH_BandHM
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure.Band

section
open RH.Thesis Filter Topology
open ArithmeticFunction RH.BandHM

/-- **The minorant for the band base.** `ℓ` is continuous and, on `[0,45]` (so on `(0,T₀]`),
`ℓ ≤ m - μ ≤ ℓ + 2.5·10⁻¹³`. -/
@[blueprint "thm:rh-archenclosure-band-ell-enclosure"]
theorem ell_enclosure (τ : ℝ) (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    ell τ ≤ collapsedMultiplier x₀ τ - farFloor x₀ T₀ ∧
    collapsedMultiplier x₀ τ - farFloor x₀ T₀ ≤ ellUp τ ∧
    ellUp τ - ell τ ≤ 25 / 10 ^ 14 := by p2m_exact_reverting @P2MW.S_RH_ArchEnclosure_Band_ell_enclosure.solution

end

end RH.ArchEnclosure.Band
