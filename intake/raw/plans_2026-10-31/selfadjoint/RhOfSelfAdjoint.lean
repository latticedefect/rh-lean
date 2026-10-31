import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

namespace RH.Shot

/-- The self-adjoint door with its real-axis hypothesis discharged by the sealed `riemannZeta_ne_zero_of_real`:
only `hsa` is left. -/
theorem rh_of_selfAdjoint
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0) : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    zeta_ne_zero_of_selfAdjoint_of_noRealZero hsa
      (fun σ h1 h2 => riemannZeta_ne_zero_of_real σ (by linarith) h2) s hs

end RH.Shot
