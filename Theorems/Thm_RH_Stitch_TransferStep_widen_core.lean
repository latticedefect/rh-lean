-- NEW statement (no frozen source declaration): written 2026-11-06 for Gate A, plan dag/plans/2026-11-06_wire_leaf.md
-- (Tom: "go through it and wire it up"). The statement is verbatim the intake hole RH.Stitch.TransferStep.widen_core of
-- intake/raw/plans_2026-11-01/stitch/Stitch.lean@9c842bf (line 1130), left out when unit 22 vendored Stitch.lean.
-- statement only, by sorry. It is the hypothesis of the sealed RH.Stitch.riemannHypothesis_of_widen_core.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_widen_core
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Stitch.TransferStep

/-- **The integer widening step (open).** For every integer `n ≥ 2`: photon-free positivity at level `n` gives
`0 ≤ weilForm n g` on every pole-free window `g` of the wider level `n + 1`. Tier Conjecture: RH-strength
(`widen_core_iff`: it is photon-free positivity at level `n + 1`); with the sealed `riemannHypothesis_of_widen_core` it
gives `RiemannHypothesis`, and it is the one open input of the root's leaf. -/
@[blueprint "thm:rh-stitch-transferstep-widen-core"]
theorem widen_core (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_widen_core.solution

end RH.Stitch.TransferStep
