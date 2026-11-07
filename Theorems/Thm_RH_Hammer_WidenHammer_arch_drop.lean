-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenHammer.lean@c7492c41 (whole file; commit c7492c41, the dilation family: widen_core as a dilation step) :: RH.Plans.Hammer.WidenHammer.arch_drop
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenHammer.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenHammer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenHammer_arch_drop
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic

namespace RH.Hammer.WidenHammer

section
open RH.Thesis

/-- For $\lambda\ge1$ and $u\ge0$, $k(u/\lambda)\le k(u)$. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the dilation reformulation: archKernel(u/λ) ≤ archKernel(u) for λ ≥ 1: dilation lowers the archimedean energy. -/
@[blueprint "thm:rh-hammer-widenhammer-arch-drop"]
theorem arch_drop (lam u : ℝ) (hl : 1 ≤ lam) (hu : 0 ≤ u) : archKernel (u / lam) ≤ archKernel u := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenHammer_arch_drop.solution

end

end RH.Hammer.WidenHammer
