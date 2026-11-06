-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean@c7492c41 (whole file; commit c7492c41, Schur/Galerkin coercivity step) :: RH.Plans.Hammer.GalerkinStep.schur_two
-- (intake copy intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean; laid out at the pin as module Plans.Nov05.Hammer.GalerkinStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_GalerkinStep_schur_two
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Hammer.GalerkinStep

section

/-- If $m,c\ge0$ and $\beta^2\le mc$ then $mx^2-2\beta xy+cy^2\ge0$ for all real $x,y$. Proof path: tool for RH.ConnectWeil.riemannHypothesis_of_matrices / widenCore_of_galerkin (PFMat); attached to no route — 2x2 Schur step: m x^2-2 beta x y+c y^2>=0 when m,c>=0, beta^2<=mc -/
@[blueprint "thm:rh-hammer-galerkinstep-schur-two"]
theorem schur_two {m c β x y : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hβ : β ^ 2 ≤ m * c) :
    0 ≤ m * x ^ 2 - 2 * β * x * y + c * y ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_GalerkinStep_schur_two.solution

end

end RH.Hammer.GalerkinStep
