import Vendor.P2M.Theorems.Thm_ConnesRZ_explicit_formula_C2
import Vendor.P2M.Theorems.Thm_ConnesRZ_mellinHat_conv_starInv_pair
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula
set_option autoImplicit false
open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Convolution
noncomputable section
namespace Zeta23.EF
private theorem continuous_tilde {g : ℝ → ℂ} (hg : Continuous g) : Continuous (tilde g) :=
  Complex.continuous_conj.comp (hg.comp continuous_neg)
private theorem hasCompactSupport_tilde {g : ℝ → ℂ} (hgs : HasCompactSupport g) :
    HasCompactSupport (tilde g) :=
  (hgs.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := fun w : ℂ => conj w) (map_zero _)
private theorem weilTest_contDiff {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hfs : HasCompactSupport f) :
    ContDiff ℝ 2 (weilTest f g) := by
  have := hfs.contDiff_convolution_left (n := 2) (L := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
    hf (continuous_tilde hg).locallyIntegrable
  simpa [weilTest] using this
private theorem weilTest_hasCompactSupport {f g : ℝ → ℂ}
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasCompactSupport (weilTest f g) :=
  hfs.convolution _ (hasCompactSupport_tilde hgs)



end Zeta23.EF
namespace ConnesRZArithmetic
private lemma conv_starInv_eq_weilTest (f g : ℝ → ℂ) :
    ConnesRZ.conv f (ConnesRZ.starInv g) = Zeta23.EF.weilTest f g := by
  funext t
  rfl
private lemma conv_starInv_contDiff_two (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hg : Continuous g) (hfs : HasCompactSupport f) :
    ContDiff ℝ 2 (ConnesRZ.conv f (ConnesRZ.starInv g)) := by
  rw [conv_starInv_eq_weilTest]
  exact Zeta23.EF.weilTest_contDiff hf hg hfs
private lemma conv_starInv_hasCompactSupport (f g : ℝ → ℂ)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasCompactSupport (ConnesRZ.conv f (ConnesRZ.starInv g)) := by
  rw [conv_starInv_eq_weilTest]
  exact Zeta23.EF.weilTest_hasCompactSupport hfs hgs

end ConnesRZArithmetic
open ConnesRZ
-- rule WRAP (solution only; other lemmas private)
theorem _root_.P2MW.S_ConnesRZ_spectral_weil_pair_hasSum.solution (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hg : Continuous g) (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * (mellinHat f ρ.1 *
        (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) ρ.1))))
      (weilDistribution (conv f (starInv g))) := by
  have h := explicit_formula_C2 (conv f (starInv g))
    (ConnesRZArithmetic.conv_starInv_contDiff_two f g hf hg hfs)
    (ConnesRZArithmetic.conv_starInv_hasCompactSupport f g hfs hgs)
  simpa only [mellinHat_conv_starInv_pair f g hf.continuous hg hfs hgs] using h
