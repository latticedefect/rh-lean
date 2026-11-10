-- NEW statement (no frozen source declaration): a DAG composition written 2026-11-10 (Tom: "wire them in"). The live
-- path's open statement (the widening step at every n ≥ 2, the hypothesis of the sealed riemannHypothesis_of_widen_core)
-- in the form of the fold-rung route's input, through the sealed widen_core_iff_riemannHypothesis and rungDefinite_all_iff_rh.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_widen_core_iff_rungDefinite_all
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Real.Basic

namespace RH.Connections.Wire

open RH.Thesis

/-- The widening step at every integer `n ≥ 2` (photon-free positivity at level `n` gives `0 ≤ weilForm n g` on every
pole-free window `g` of level `n + 1`) holds if and only if every rung `2 < D ≤ 4` is definite (`RungDefinite D`).
Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — that door's hypothesis is
the fold-rung route's input, so the two routes have one open statement. -/
@[blueprint "thm:rh-connections-wire-widen-core-iff-rungdefinite-all"]
theorem widen_core_iff_rungDefinite_all :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      (∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D) := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_widen_core_iff_rungDefinite_all.solution

end RH.Connections.Wire
