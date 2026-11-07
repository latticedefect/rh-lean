import Scan.plans_2026_10_30.ZetaPoleDoor
import Theorems
open Filter Set
-- ZetaPoleDoor.door follows from the sealed door (defeq of CC)
example (g : ℂ → ℂ) (hg : TendstoLocallyUniformlyOn ZetaPoleDoor.CC g atTop {s : ℂ | 1/2 < s.re}) {s : ℂ} (hs : 1/2 < s.re) : riemannZeta s ≠ 0 :=
  RH.DeepRH.zeta_pole_corrected_door g hg s hs
example (g : ℂ → ℂ) (hg : TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
        Complex.exp (∫ t in Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ))) g atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := ZetaPoleDoor.zeta_pole_corrected_door g hg
