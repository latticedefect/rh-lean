-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean@c7492c41 (whole file; commit c7492c41, Schur/Galerkin coercivity step) :: RH.Plans.Hammer.GalerkinStep.galerkin_nonneg
-- (intake copy intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean; laid out at the pin as module Plans.Nov05.Hammer.GalerkinStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_GalerkinStep_galerkin_nonneg
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic

namespace RH.Hammer.GalerkinStep

section

/-- If $B$ is a symmetric bilinear form with $mn_v^2\le B(v,v)$, $cn_r^2\le B(r,r)$, $|B(v,r)|\le\beta n_vn_r$, $m,c,n_v,n_r\ge0$ and $\beta^2\le mc$, then $B(v+r,v+r)\ge0$. Proof path: tool for RH.ConnectWeil.riemannHypothesis_of_matrices / widenCore_of_galerkin (PFMat); attached to no route — Galerkin positivity: Q v>=m|v|^2, Q r>=c|r|^2, |B v r|<=beta|v||r|, beta^2<=mc => Q(v+r)>=0 -/
@[blueprint "thm:rh-hammer-galerkinstep-galerkin-nonneg"]
theorem galerkin_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ a b, B a b = B b a) (nv nr : ℝ) (v r : E) {m c β : ℝ}
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hβ : β ^ 2 ≤ m * c) (hnv : 0 ≤ nv) (hnr : 0 ≤ nr)
    (hQv : m * nv ^ 2 ≤ B v v) (hQr : c * nr ^ 2 ≤ B r r) (hX : |B v r| ≤ β * nv * nr) :
    0 ≤ B (v + r) (v + r) := by p2m_exact_reverting @P2MW.S_RH_Hammer_GalerkinStep_galerkin_nonneg.solution

end

end RH.Hammer.GalerkinStep
