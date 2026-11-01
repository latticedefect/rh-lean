import Theorems.Thm_RH_KreinLanger_W_ip_isometry

/-!
# Fixed ⟂ odd on the repository's Brandt module (2026-10-31)
`FixedOdd.lean` instantiated on the sealed objects: `RH.BrandtTower` (Definitions) and the sealed
`RH.KreinLanger.W_ip_isometry` (the level involution `T p` = Atkin–Lehner = the Frobenius flip is an isometry of the
Eichler inner product). A `T p`-fixed vector is orthogonal to every `T p`-odd vector; at a flip-fixed class (the CM
classes `j = 0, 1728, −3375, 287496`, class number one, F_p-rational: receipts `ricci_flip`, `flip_pendants`) every odd
vector (the ε = −1 sector: the golden pair at 107, 167, 191, …) vanishes, so the Ricci-flow surgery, which sheds exactly
those classes, traps nothing odd (`ricci_sign`); the photon is fixed, so the odd sector has no photon part (Ward).
LSP- and `lake env lean`-checked at the pin, pure trio. Intake (not built).
-/

namespace RH.BrandtTower
open Matrix

variable {p : ℕ} (B : BrandtTower p)

/-- **Fixed ⟂ odd.** -/
theorem ip_fixed_odd {x u : Fin B.H → ℂ} (hx : B.T p *ᵥ x = x) (hu : B.T p *ᵥ u = -u) : B.ip x u = 0 := by
  have h := RH.KreinLanger.W_ip_isometry B x u
  rw [hx, hu] at h
  have hneg : B.ip x (-u) = - B.ip x u := by
    simp [RH.BrandtTower.ip, RH.BrandtTower.eip, Finset.sum_neg_distrib]
  rw [hneg] at h
  have : (2 : ℂ) * B.ip x u = 0 := by linear_combination -h
  simpa using this

/-- **No odd mass at a flip-fixed class.** -/
theorem odd_vanishes_at_fixed {v : Fin B.H} (hv : B.T p *ᵥ Pi.single v 1 = Pi.single v 1) {u : Fin B.H → ℂ}
    (hu : B.T p *ᵥ u = -u) : u v = 0 := by
  have h := B.ip_fixed_odd hv hu
  simp only [RH.BrandtTower.ip, RH.BrandtTower.eip] at h
  rw [Finset.sum_eq_single v (fun i _ hi => by simp [hi]) (by simp)] at h
  have hw : B.weight v ≠ 0 := (B.weight_pos v).ne'
  simpa [hw] using h

/-- **Ward reading:** the photon is fixed, so the odd sector has no photon component. -/
theorem photon_ip_odd {u : Fin B.H → ℂ} (hu : B.T p *ᵥ u = -u) : B.ip (photon B.H) u = 0 :=
  B.ip_fixed_odd B.photon_level hu

end RH.BrandtTower
