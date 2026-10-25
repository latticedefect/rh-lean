import RHClose.BandEncl
import RHClose.BandCertRowsW
import RHClose.BandCertRowsC
import RHClose.BandCertRowsA
import RHClose.BandCertRowsE
import RHClose.BandCertRowsI
import RHClose.BandCertRowsD
import RHClose.ListPSDCertificate
import RHClose.BandLegendre299
import RiemannHypothesis.TowerLimit

/-!
# Phase 3: Weil positivity on `(1, 2.99]`, kernel-checked, with no external numerics

The band pencil's quadratic form is nonnegative (`ListPSDCertificate.quadForm_nonneg_of_lists` with the literal
certificate `BandCertData` and its row checks `BandCertRows*`, and `BandEncl.hencl`), hence `hML`
(`Band299Certificate.hML_of_quadForm_nonneg`), hence stability on `(1, 2.99]`
(`BandLegendre299.stability_band_299_of_legendrePencil`). With the constant witness of
`verification/September21TowerBand299`, `TowerLimitIdentity` holds on `(1, 2.99]` (`towerLimitIdentity_band_299`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace RHClose.BandTheorem

open RiemannHypothesis RiemannHypothesis.BandKernel RHClose.IntMatrixCheck RHClose.BandCertData RHClose.Band299Certificate

theorem squares : Square 45 VT ∧ Square 45 M ∧ Square 45 R ∧ Square 45 U ∧ Square 45 C ∧ Square 45 E ∧
    WT.length = 45 ∧ WabsT.length = 45 := by
  unfold Square
  decide +kernel

/-- **The pencil of `hML` is positive semidefinite.** -/
theorem pencil_psd (x : Fin J₀ → ℝ) : 0 ≤ PSDCertificate.quadForm pencil x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := squares
  exact RHClose.ListPSDCertificate.quadForm_nonneg_of_lists (n := 45) VT M WT C U R WabsT E s (2 ^ 60) (2 ^ 100)
    (by positivity) (by positivity) (Int.cast_ne_zero.mpr (by decide +kernel)) h1 h2 h3 h4 h5 h6 h7 h8
    RHClose.BandCertRowsW.all RHClose.BandCertRowsC.all RHClose.BandCertRowsA.all RHClose.BandCertRowsE.all
    RHClose.BandCertRowsI.all RHClose.BandCertRowsD.all pencil pencil_symm RHClose.BandEncl.hencl x

/-- **Weil positivity on `(1, 2.99]`, unconditionally.** -/
theorem stability_band_299 :
    ∀ y : ℝ, 1 < y → y ≤ x₀ → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  RHClose.BandLegendre299.stability_band_299_of_legendrePencil (hML_of_quadForm_nonneg pencil_psd)

/-- **`TowerLimitIdentity` on `(1, 2.99]`, unconditionally.** -/
theorem towerLimitIdentity_band_299 (x : ℝ) (hx1 : 1 < x) (hxle : x ≤ x₀) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  intro g hg
  exact ⟨fun _ => weilForm x g, fun _ => stability_band_299 x hx1 hxle g hg, tendsto_const_nhds⟩

end RHClose.BandTheorem

#print axioms RHClose.BandTheorem.pencil_psd
#print axioms RHClose.BandTheorem.stability_band_299
#print axioms RHClose.BandTheorem.towerLimitIdentity_band_299
