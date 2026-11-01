import Theorems.Thm_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer
import Theorems.Thm_RH_Thesis_CC_Band_photonFree_le_seventeen_tenths
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# The stitched argument for RH, with its holes named (2026-11-01)
Tom: "the main argument you could stitch to close Riemann with sorry and let a sonnet find it with all this meaty work".
Everything below is sealed except the two `sorry` holes:
* `base_gap`: photon-free positivity on `17/10 < x ≤ 2` (the sealed base case reaches `17/10`; Connes–Consani Theorem 1
  covers `x ≤ 2` on the `∫ g = 0` hyperplane given N1/N2; the band method stalls near 1.75). Not RH-strength.
* `transfer_step`: if photon-free positivity holds at level `x ≥ 2`, it holds on `[x, x + 1]`. This IS the content of RH
  (`photonFree_iff_rh`). Its known structure (units 17–20, receipt `parity_gap`): the form is `A₀ + 2|cosh⟩⟨cosh|` with `A₀`
  a reflection-symmetric Perron–Frobenius operator (`simple_even_ground`), one ghost ≈ `cosh` (the pole), and
  positivity ⟺ photon-free positivity ∧ `R(1 + 2R) ≥ 0` (`nonneg_iff_photonFree_and_resolvent`), `R = ⟨cosh, A₀⁻¹ cosh⟩ → −½`.
  New primes in `(x, y]` add negative off-diagonal (Z-matrix) entries `−2Λ(n)/√n`.
-/

open RH.Thesis

namespace RH.Stitch

/-- Hole 1 (not RH-strength). -/
theorem base_gap : ∀ x : ℝ, 17 / 10 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x := by
  sorry

/-- Hole 2 (RH-strength): the transfer step. -/
theorem transfer_step : ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
    ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y := by
  sorry

theorem base : ∀ x : ℝ, 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x := by
  intro x hx hx2
  by_cases h : x ≤ 17 / 10
  · exact fun g hg hM => RH.Thesis.CC.Band.photonFree_le_seventeen_tenths x hx h g hg hM
  · exact base_gap x (not_le.mp h) hx2

/-- **RH, stitched.** Sealed reductions plus the two holes. -/
theorem riemann_hypothesis_stitched : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero
    (RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer base transfer_step)

end RH.Stitch

