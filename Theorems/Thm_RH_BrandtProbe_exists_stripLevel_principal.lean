-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripRow.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtProbe.exists_stripLevel_principal as RH.BrandtProbe.exists_stripLevel_principal (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtProbe_exists_stripLevel_principal
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex Real Matrix

namespace BrandtProbe
open BrandtTower CMStrip

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

/-- **O2.3** The principal row of a row family for a strip target is a `StripLevel T`, with the row's coefficients
at every index and the row's dual. Extra hypothesis versus OpenAI: `hP`, the principal row is photon-free. -/
@[blueprint "thm:brandt-strip-level-principal"]
theorem exists_stripLevel_principal (F : RowFamily B T.toTarget) (Dl : DualRow F) (hH : 0 < B.H)
    (hP : B.ip (photon B.H) (F.rowVec F.principal) = 0)
    (hmass : F.cuspMass F.principal = 6) (hc : F.c = 6) (hN : 0 < F.N) :
    ∃ L : StripLevel T, L.c = 6 ∧ L.N = F.N ∧ L.q = Dl.q ∧ L.D = Dl.D F.principal ∧
      ∀ n, L.coeff n = F.coeff F.principal n := by p2m_exact_reverting @P2MW.S_RH_BrandtProbe_exists_stripLevel_principal.solution

end BrandtProbe

end

end RH
