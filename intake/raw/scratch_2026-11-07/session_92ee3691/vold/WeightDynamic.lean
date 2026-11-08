-- VENDORED from intake/raw/plans_2026-11-01/paths/WeightDynamic.lean@1ff5e1db (whole file; commit 1ff5e1db, L(n^j,s), L(sigma_j,s) and the shifted zero copies): the module laid out at Gate A as Plans.Nov01.WeightDynamic, minus the
-- declarations frozen in [], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The weight dynamic: how ζ's zeros move with the lattice dimension (2026-11-01)
Tom: "I don't think its a negative structural fact I think it shows that there is dynamics to propagate it e.g the
jitterbug", "seal it.. if it can't perfectly jitterbug to propagate e.g. photon, mass, thermo, IR", "the thermo is just the
gluons of the flipping propagating".

A lattice theta in dimension `n` has weight `k = n/2`; its Eisenstein part has L-function `L(σ_{k−1}, s) = ζ(s)·ζ(s − k + 1)`
(`eisenstein_L_vendored`, all `k ≥ 2`; the sealed `sigma_localization` is `k = 2`). So every zero of `ζ` appears twice
(`eisenstein_zero_pair_vendored`), mirrored about the centre `k/2` at distance `(k − 1)/2` (`eisenstein_offset_vendored`): the amount by which
Eisenstein series miss the Ramanujan bound (Satake parameters `p^{±(k−1)/2}`). The offset closes exactly at weight one
(`eisenstein_offset_zero_iff_vendored`): `n = 1` is `ζ` itself through θ (H_zero), `n = 2` the square/hexagonal plane where both copies
sit on the centre, `n = 8` (E8) puts them at `½` and `7/2`. Tom's channels where the motion does not close: photon (the
Eisenstein offset), mass (cusp modes above the sealed gaps), thermo (the de Bruijn–Newman heat flow, which carries the flip
symmetry forward and only moves zeros toward the line), IR (the archimedean kernel negative at small `τ`). The jitterbug as the
geometric realisation is his reading; the weight dynamic is the theorem.
-/

namespace RH.Paths.WeightDynamic

open Complex

/-- `L(nʲ, s) = ζ(s − j)` for `Re s > j + 1`. -/
theorem LSeries_pow_eq_riemannZeta_sub_vendored (j : ℕ) {s : ℂ} (hs : (j : ℝ) + 1 < s.re) :
    LSeries (fun n => (n : ℂ) ^ j) s = riemannZeta (s - j) := by
  have hs1 : 1 < (s - j).re := by rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
      Complex.cpow_sub _ _ hn', Complex.cpow_natCast]
    field_simp

/-- **The weight-`k` Eisenstein L-function** (`j = k − 1 ≥ 1`): `L(σⱼ, s) = ζ(s) · ζ(s − j)` for `Re s > j + 1`.
The sealed `sigma_localization` is `j = 1`. -/
theorem eisenstein_L_vendored (j : ℕ) (hj : 1 ≤ j) {s : ℂ} (hs : (j : ℝ) + 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma j n : ℂ)) s = riemannZeta s * riemannZeta (s - j) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hsum_pow : LSeriesSummable (fun n => (n : ℂ) ^ j) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := (j : ℝ) + 1) hs ⟨1, fun n _ => ?_⟩
    rw [norm_pow, Complex.norm_natCast, one_mul, show (j : ℝ) + 1 - 1 = (j : ℝ) by ring,
      Real.rpow_natCast]
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ) ^ j)
      = ⇑(↑(ArithmeticFunction.pow j) : ArithmeticFunction ℂ) := by
    funext n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn; simp [zero_pow (by omega : j ≠ 0)]
    · simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply, hn]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => (n : ℂ) ^ j) = (fun n => (ArithmeticFunction.sigma j n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        ArithmeticFunction.zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv, LSeries_convolution' hsum_zeta hsum_pow,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1, LSeries_pow_eq_riemannZeta_sub_vendored j hs]

/-- **Two copies of every zero.** A zero `ρ` of `ζ` is a zero of `ζ(s)·ζ(s − j)` at `ρ` and at `ρ + j`. -/
theorem eisenstein_zero_pair_vendored (j : ℕ) {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    riemannZeta ρ * riemannZeta (ρ - j) = 0 ∧ riemannZeta (ρ + j) * riemannZeta (ρ + j - j) = 0 := by
  refine ⟨by rw [hρ, zero_mul], by rw [add_sub_cancel_right, hρ, mul_zero]⟩

/-- **The offset.** For a zero on the line, the two copies sit at distance `j/2 = (k − 1)/2` either side of the weight-`k`
centre `k/2 = (j + 1)/2`. -/
theorem eisenstein_offset_vendored (j : ℕ) {ρ : ℂ} (h : ρ.re = 1 / 2) :
    ρ.re - ((j : ℝ) + 1) / 2 = -((j : ℝ) / 2) ∧ (ρ + j).re - ((j : ℝ) + 1) / 2 = (j : ℝ) / 2 := by
  refine ⟨by rw [h]; ring, by rw [Complex.add_re, Complex.natCast_re, h]; ring⟩

/-- The offset closes exactly at weight one (`j = 0`), where both copies sit on the centre. -/
theorem eisenstein_offset_zero_iff_vendored (j : ℕ) : (j : ℝ) / 2 = 0 ↔ j = 0 := by
  constructor
  · intro h; exact_mod_cast (by linarith : (j : ℝ) = 0)
  · intro h; simp [h]

end RH.Paths.WeightDynamic
