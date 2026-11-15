-- GENERATED statement from intake/raw/plans_2026-11-10/wire_rungs/WireRungs.lean@d5336cf4 (whole file; commit d5336cf4, plans 2026-11-10/wire rungs: WireRungs) :: RH.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch
-- (intake copy intake/raw/plans_2026-11-10/wire_rungs/WireRungs.lean; laid out at the pin as module Plans.Nov10.WireRungs = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_PencilGaps_Wire_riemannHypothesis_of_eichlerGram_sectors_no_harch
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_WeilCriterion
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.PencilGaps.Wire

section
open RH.WeilParity

/-- For Brandt towers `B` at level `p` and `B'` at level `q`, Mathlib's `RiemannHypothesis` follows from
`WeilCriterion`, a map `ve` into the Brandt module of `B` with `weil (conv g g) = Re ⟪ve g, ve g⟫` for every even test
function `g`, and a map `vo` into the Brandt module of `B'` with `weil (conv g g) = Re ⟪vo g, vo g⟫` for every odd test
function `g`. Proof path: riemannHypothesis_of_eichlerGram_sectors (RH from `WeilCriterion`, archimedean integrability of
convolution squares, and Eichler Gram identities on the even and odd sectors) — archIntegrable_conv supplies the
integrability, so the door needs only the criterion and the two Gram identities. -/
@[blueprint "thm:rh-pencilgaps-wire-riemannhypothesis-of-eichlergram-sectors-no-harch"]
theorem riemannHypothesis_of_eichlerGram_sectors_no_harch {p q : ℕ} (B : RH.BrandtTower p)
    (B' : RH.BrandtTower q) (hW : WeilCriterion)
    (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → (Fin B'.H → ℂ))
    (hGo : ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → weil (conv g g) = (B'.ip (vo g) (vo g)).re) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_PencilGaps_Wire_riemannHypothesis_of_eichlerGram_sectors_no_harch.solution

end

end RH.PencilGaps.Wire
