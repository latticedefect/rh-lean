-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripRow.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.BrandtProbe.brandt_rows_zeroFree_iff as RH.BrandtProbe.brandt_rows_zeroFree_iff (proof cut at `:=`, `by sorry`).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtProbe_brandt_rows_zeroFree_iff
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
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open Filter Topology Complex Real Matrix

namespace BrandtProbe
open BrandtTower CMStrip

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

/-- **O5.5** Over a family of Brandt levels (one row family and dual per level, `q_k → ∞`,
`N_k/(√q_k log q_k) → ∞`), `T.L` is zero-free on `Re s > θ` iff the forward Brandt levels are eventually zero-free on
every compact of `Re s > θ`; the levels are the strip levels of O2.3, with the rows' coefficients. Extra hypotheses
versus OpenAI: `hP` (principal rows photon-free) and `hL2 : T.L 2 ≠ 0`. -/
@[blueprint "thm:brandt-rows-zerofree-iff"]
theorem brandt_rows_zeroFree_iff (hL2 : T.L 2 ≠ 0) {pk : ℕ → ℕ} (Bk : ∀ k, BrandtTower (pk k))
    (Fk : ∀ k, RowFamily (Bk k) T.toTarget) (Dk : ∀ k, DualRow (Fk k)) (hH : ∀ k, 0 < (Bk k).H)
    (hP : ∀ k, (Bk k).ip (photon (Bk k).H) ((Fk k).rowVec (Fk k).principal) = 0)
    (hmass : ∀ k, (Fk k).cuspMass (Fk k).principal = 6) (hc : ∀ k, (Fk k).c = 6) (hN : ∀ k, 0 < (Fk k).N)
    (hq : Tendsto (fun k => (Dk k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((Fk k).N : ℝ) / (Real.sqrt (Dk k).q * Real.log (Dk k).q)) atTop atTop)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ∃ levels : ℕ → StripLevel T,
      (∀ k, (levels k).c = 6 ∧ (levels k).N = (Fk k).N ∧ (levels k).q = (Dk k).q ∧
        ∀ n, (levels k).coeff n = (Fk k).coeff (Fk k).principal n) ∧
      ((∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
        ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0) := by p2m_exact_reverting @P2MW.S_RH_BrandtProbe_brandt_rows_zeroFree_iff.solution

end BrandtProbe

end

end RH
