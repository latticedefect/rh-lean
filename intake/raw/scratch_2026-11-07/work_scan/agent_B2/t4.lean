import Scan.plans_2026_11_01.debruijn.Connect
import Scan.plans_2026_11_01.debruijn.DeBruijnLadder
import Scan.plans_2026_11_03.fill.FillDeBruijn
import Scan.plans_2026_11_05.hammer.DeBruijnWired
import Scan.plans_2026_11_05.dimension_collapse.JensenHardyCollapse
open Complex RH.Thesis.Polya

namespace T
-- Connect vs FillDeBruijn
example {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {z : ℂ} (hz : H 0 z = 0) : |z.im| ≤ θ - 1 / 2 :=
  RH.Plans.FillDeBruijn.stripAt_zero_of_zero_free hzf z hz
example (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) {z : ℂ} (hz : H 0 z = 0) : |z.im| ≤ 3 / 8 := by
  have := RH.Plans.FillDeBruijn.stripAt_zero_of_zero_free hzf z hz
  linarith
example (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0)
    (hT : RH.Bridge.DeBruijn.DeBruijnTransfer (3 / 8)) : ∀ t : ℝ, 9 / 128 ≤ t → RealRooted t :=
  RH.Plans.FillDeBruijn.realRooted_of_sevenEighths hzf
example (t : ℝ) : RealRooted t ↔ RH.Plans.FillDeBruijn.StripAt t 0 := RH.Plans.FillDeBruijn.realRooted_iff_stripAt_zero t
-- Ladder vs Connect/FD: near_line with local IsNontrivialZero
example {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {ρ : ℂ} (h : RH.Bridge.DeBruijn.IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 :=
  RH.Plans.FillDeBruijn.near_line_of_zero_free hzf h
example {θ : ℝ} (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {ρ : ℂ} (h : RH.Thesis.IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ θ - 1 / 2 :=
  RH.Bridge.DeBruijn.near_line_of_zero_free hzf h
example (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) {ρ : ℂ} (h : RH.Thesis.IsNontrivialZero ρ) : |ρ.re - 1 / 2| ≤ 3 / 8 := by
  have := RH.Plans.FillDeBruijn.near_line_of_zero_free hzf h; norm_num at this ⊢; linarith
-- FD Part 1 vs Connect StripAt
example (t : ℝ) : RH.Bridge.DeBruijn.StripAt t 0 ↔ RH.Plans.FillDeBruijn.StripAt t 0 := Iff.rfl
end T
-- Jensen: rh_of_jensen_hyperbolic uses?
#print axioms RH.Plans.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic
#print axioms RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero
#print axioms RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_le_eighth_filled
