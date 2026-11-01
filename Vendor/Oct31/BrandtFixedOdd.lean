-- VENDORED from intake/raw/plans_2026-10-31/ricci/BrandtFixedOdd.lean@3fae58e (namespace RH.BrandtTower): the module laid out at Gate A as Plans.Oct31.BrandtFixedOdd, minus the
-- declarations frozen in [], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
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
theorem ip_fixed_odd_vendored {x u : Fin B.H → ℂ} (hx : B.T p *ᵥ x = x) (hu : B.T p *ᵥ u = -u) : B.ip x u = 0 := by
  have h := RH.KreinLanger.W_ip_isometry B x u
  rw [hx, hu] at h
  have hneg : B.ip x (-u) = - B.ip x u := by
    simp [RH.BrandtTower.ip, RH.BrandtTower.eip, Finset.sum_neg_distrib]
  rw [hneg] at h
  have : (2 : ℂ) * B.ip x u = 0 := by linear_combination -h
  simpa using this

/-- **No odd mass at a flip-fixed class.** -/
theorem odd_vanishes_at_fixed_vendored {v : Fin B.H} (hv : B.T p *ᵥ Pi.single v 1 = Pi.single v 1) {u : Fin B.H → ℂ}
    (hu : B.T p *ᵥ u = -u) : u v = 0 := by
  have h := B.ip_fixed_odd_vendored hv hu
  simp only [RH.BrandtTower.ip, RH.BrandtTower.eip] at h
  rw [Finset.sum_eq_single v (fun i _ hi => by simp [hi]) (by simp)] at h
  have hw : B.weight v ≠ 0 := (B.weight_pos v).ne'
  simpa [hw] using h

/-- **Ward reading:** the photon is fixed, so the odd sector has no photon component. -/
theorem photon_ip_odd_vendored {u : Fin B.H → ℂ} (hu : B.T p *ᵥ u = -u) : B.ip (photon B.H) u = 0 :=
  B.ip_fixed_odd_vendored B.photon_level hu

theorem ip_neg_left' (x u : Fin B.H → ℂ) : B.ip (-x) u = - B.ip x u := by
  simp [RH.BrandtTower.ip, RH.BrandtTower.eip, Finset.sum_neg_distrib]

theorem ip_add_left' (x y u : Fin B.H → ℂ) : B.ip (x + y) u = B.ip x u + B.ip y u := by
  simp [RH.BrandtTower.ip, RH.BrandtTower.eip, add_mul, Finset.sum_add_distrib]

/-- Odd ⟂ fixed, the other order. -/
theorem ip_odd_fixed_vendored {x u : Fin B.H → ℂ} (hx : B.T p *ᵥ x = -x) (hu : B.T p *ᵥ u = u) : B.ip x u = 0 := by
  have h := RH.KreinLanger.W_ip_isometry B x u
  rw [hx, hu, ip_neg_left'] at h
  have : (2 : ℂ) * B.ip x u = 0 := by linear_combination -h
  simpa using this

/-- **Born–Gross weights split by the flip.** Write a CM vector `P = Pe + Po` (`T p Pe = Pe`, `T p Po = -Po`; at the
three CM(−108) points `T p` acts as a reflection in `S₃`, H78). For a form `f` with `T p f = ±f`, the amplitude
`⟨P, f⟩`, whose square over `‖f‖²` is the Gross–Waldspurger weight `w_f` of `CMWindow.Level`, comes only from the part
of the same parity: ε = +1 forms see only `Pe`, ε = −1 forms only `Po`. -/
theorem amplitude_split_vendored {Pe Po f : Fin B.H → ℂ} (he : B.T p *ᵥ Pe = Pe) (ho : B.T p *ᵥ Po = -Po) :
    (B.T p *ᵥ f = f → B.ip (Pe + Po) f = B.ip Pe f) ∧
    (B.T p *ᵥ f = -f → B.ip (Pe + Po) f = B.ip Po f) := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · rw [ip_add_left', B.ip_odd_fixed_vendored ho hf, add_zero]
  · rw [ip_add_left', B.ip_fixed_odd_vendored he hf, zero_add]

end RH.BrandtTower
