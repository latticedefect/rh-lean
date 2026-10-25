-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripRow.lean @ 677706748 :: BrandtBridge.Bridge.BrandtProbe.brandt_rows_zeroFree_iff
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtProbe_brandt_rows_zeroFree_iff.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtProbe_exists_stripLevel_principal', 'RH_CMStrip_strip_zeroFree_iff_at'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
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
import Theorems.Thm_RH_BrandtProbe_exists_stripLevel_principal
import Theorems.Thm_RH_CMStrip_strip_zeroFree_iff_at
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from StripRow.lean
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
theorem _root_.P2MW.S_RH_BrandtProbe_brandt_rows_zeroFree_iff.solution (hL2 : T.L 2 ≠ 0) {pk : ℕ → ℕ} (Bk : ∀ k, BrandtTower (pk k))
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
        ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0) := by
  classical
  have hex := fun k => exists_stripLevel_principal (Fk k) (Dk k) (hH k) (hP k) (hmass k) (hc k) (hN k)
  choose levels hlev using hex
  refine ⟨levels, fun k => ⟨(hlev k).1, (hlev k).2.1, (hlev k).2.2.1, (hlev k).2.2.2.2⟩, ?_⟩
  have hc' : ∀ k, (levels k).c = 6 := fun k => (hlev k).1
  have hq' : Tendsto (fun k => (levels k).q) atTop atTop := by
    simpa only [fun k => (hlev k).2.2.1] using hq
  have hNlog' : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop := by
    simpa only [fun k => (hlev k).2.2.1, fun k => (hlev k).2.1] using hNlog
  exact CMStrip.strip_zeroFree_iff_at hL2 levels hc' hq' hNlog' hθ

end BrandtProbe

end

end RH
