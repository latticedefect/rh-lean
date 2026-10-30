-- NEW statement (no source declaration): written 2026-10-29, plan dag/plans/2026-10-29_closing_shot.md §9
-- (Tom: "do it in lean", the edge supplies the archimedean term); statement only, by sorry; proof in the plan.
import Architect
import P2M.Util
import Solutions.S_RH_Shot_besselKernel_tendsto_Gamma
import Definitions.Def_RH_Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Filter Topology

namespace RH.Shot

/-- **The K-Bessel edge carries the archimedean Gamma factor.** For `Re ν > 0`, `(x/2)^ν · k_ν(x) → Γ(ν)` as `x → 0⁺`,
where `k_ν(x) = ∫₀^∞ e^{−x(t+1/t)/2} t^{ν−1} dt = 2K_ν(x)` is the sealed `besselKernel`. -/
@[blueprint "thm:shot-besselkernel-tendsto-gamma"]
theorem besselKernel_tendsto_Gamma (ν : ℂ) (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => (((x / 2 : ℝ)) : ℂ) ^ ν * RH.Bessel.ArchBessel.besselKernel ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by p2m_exact_reverting @P2MW.S_RH_Shot_besselKernel_tendsto_Gamma.solution

end RH.Shot
