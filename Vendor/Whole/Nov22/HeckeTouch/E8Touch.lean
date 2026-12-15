-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/E8Touch.lean@b75b7a677 (whole file, raw).
import Vendor.Nov22.ErgoBand import Definitions.Def_U64_ErgoBand import Theorems.Thm_RH_ErgoBand_line_iff_real_angle import Theorems.Thm_RH_ErgoBand_tower_ergoregion_empty import Theorems.Thm_RH_ErgoBand_log_pos' import Theorems.Thm_RH_ErgoBand_page_spectrum_dichotomy import Theorems.Thm_RH_ErgoBand_eigen_mass_identity
import Vendor.Whole.Nov16.TouchStep

/-!
# E8Touch — the E8 code at the touch

The record's `E₈` code (`RH.Thesis.PackingE8`, `RH.DLadder`: `Θ_{E₈} = E₄`, `r_{E₈}(2m) = 240 σ₃(m)`; `RH.TouchStep`:
`σ₃(p) = e^{3τ} 2 cosh(3τ)`) read with the touch results:

* `e8_photon_at_touch`: at a prime `p`, `E₄`'s Hecke value `σ₃(p) = 1 + p³` is the photon at the touch of the rung of `p³`:
  `σ₃(p) = 2√(p³) cosh(touch (p³ + 1))`;
* `e8_touch_three`: that touch is three touches of `p`, `touch (p³ + 1) = 3 · touch (p + 1)`;
* `e8_shell_photon`: the shell of `E₈` of norm `2p` is `240` photons at that touch;
* `one_class_photon_only`: a family with one class has only the photon: every eigenvalue is `q + 1`, at the touch. The
  icosian maximal order (the `E₈` lattice over `ℚ(√5)`) has one class; the icosian tower's cusp frequencies appear above it.
-/

set_option autoImplicit false

namespace RH.E8Touch

open RH.TouchStep RH.HeckeTouch RH.ErgoBand YangMills

/-- `σ₃(p) = 1 + p³` at a prime. -/
theorem sigma_three_prime {p : ℕ} (hp : p.Prime) : ((ArithmeticFunction.sigma 3 p : ℕ) : ℝ) = 1 + (p : ℝ) ^ 3 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 3) (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]

/-- **`E₈`'s Hecke value is the photon at the touch of the rung of `p³`**: `σ₃(p) = 2√(p³) cosh(touch (p³ + 1))`. On the proof
path it is the weight-4 Eisenstein value read as the photon of `HeckeTouch.photon_at_touch` at `q = p³`. -/
theorem e8_photon_at_touch {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 3 p : ℕ) : ℝ) =
      2 * Real.sqrt ((p ^ 3 : ℕ) : ℝ) * Real.cosh (touch (((p ^ 3 : ℕ) : ℝ) + 1)) := by
  have h1 : 1 < p ^ 3 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have h := touch_equation h1
  rw [sigma_three_prime hp]
  push_cast at h ⊢
  linarith

/-- **That touch is three touches of `p`**: `touch (p³ + 1) = 3 · touch (p + 1)`. -/
theorem e8_touch_three {p : ℕ} (hp : p.Prime) :
    touch (((p ^ 3 : ℕ) : ℝ) + 1) = 3 * touch ((p : ℝ) + 1) := by
  have h := touch_pow hp.one_lt (k := 3) (by norm_num)
  push_cast at h ⊢
  exact h

/-- **The `E₈` shell of norm `2p` is `240` photons at the touch of the rung of `p³`.** -/
theorem e8_shell_photon {p : ℕ} (hp : p.Prime) :
    (RH.DLadder.rE8 p : ℝ) = 240 * (2 * Real.sqrt ((p ^ 3 : ℕ) : ℝ) * Real.cosh (touch (((p ^ 3 : ℕ) : ℝ) + 1))) := by
  rw [e8_shell_touch hp, ← e8_hecke_frequency hp, e8_photon_at_touch hp]

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **One class, only the photon**: in a family with one class every eigenvalue is `q + 1`, the photon's value at the
touch. On the proof path it is the base of the icosian tower (the maximal icosian order, one class): no cusp frequency
there. -/
theorem one_class_photon_only (h1 : Fintype.card ι = 1) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hne : v ≠ 0) : lam = (F.q : ℝ) + 1 := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 h1
  have hva : v a ≠ 0 := by
    intro h0; apply hne; funext i; rw [ha i]; exact h0
  have hsum : ∑ i, F.mass i * v i = F.mass a * v a := by
    rw [Fintype.sum_eq_single a (fun i hi => absurd (ha i) hi)]
  have hm : F.mass a * v a ≠ 0 := mul_ne_zero (F.mass_pos a).ne' hva
  have h := eigen_mass_identity F v lam hv
  rw [hsum] at h
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact absurd h hm

end RH.E8Touch

#print axioms RH.E8Touch.sigma_three_prime
#print axioms RH.E8Touch.e8_photon_at_touch
#print axioms RH.E8Touch.e8_touch_three
#print axioms RH.E8Touch.e8_shell_photon
#print axioms RH.E8Touch.one_class_photon_only
