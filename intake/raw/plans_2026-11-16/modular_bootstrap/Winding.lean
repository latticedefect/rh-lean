/-
`RH.Bootstrap.Winding` — the loops of the certificate kernel read as windings: the `k`-th winding of the loop of a prime
on the critical line is the first loop on the corner line of the rung of dimension `2k`; its weight is a Boltzmann
factor with energy `k log p` at inverse temperature `½`; the prime is the ratio of the two surface gravities of the Kerr
black hole of its rung; a prime is not a multiple winding of a shorter loop.
-/
import Mathlib
import Vendor.Whole.Nov16.Bootstrap

namespace RH.Bootstrap.Winding

open RH.Hammer.WeilCohnElkies

/-- **Winding `k` is dimension `2k`.** For a prime `p`, the `k`-th winding of its loop at the point `½ + iτ` of the
critical line, `p^{−k/2} cos(kτ log p)` (the term of the kernel's loop sum), is the real part of `p^{−w}` at
`w = (2k)/4 + i·kτ`, a point of the corner line `Re w = D/4` of the rung `D = 2k`, at height `kτ`. -/
theorem winding_rung {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (τ : ℝ) :
    ((p : ℂ) ^ (-((((2 * k : ℕ) : ℝ) : ℂ) / 4 + (((k : ℝ) * τ : ℝ) : ℂ) * Complex.I))).re
      = (1 / Real.sqrt p) ^ k * Real.cos (k * (τ * Real.log p)) := by
  have hk : -((((2 * k : ℕ) : ℝ) : ℂ) / 4 + (((k : ℝ) * τ : ℝ) : ℂ) * Complex.I)
      = (k : ℂ) * (-(1 / 2 + (τ : ℂ) * Complex.I)) := by
    push_cast
    ring
  have he : (k : ℂ) * (-((τ : ℂ) * (Real.log p : ℂ)) * Complex.I)
      = ((-(k * (τ * Real.log p)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hk, Complex.cpow_nat_mul, RH.Bootstrap.Duality.cpow_crit hp τ, div_pow, ← Complex.exp_nat_mul, he,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, Real.cos_neg]
  rw [one_div, inv_pow, div_eq_inv_mul]

/-- **The weight of a winding is a Boltzmann factor**: `(1/√p)^k = e^{−½ · k log p}`: energy `k log p`, the `k`-th
level of a mode of frequency `log p`, at inverse temperature `½`, the real part of the critical line. -/
theorem loop_boltzmann {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (1 / Real.sqrt p) ^ k = Real.exp (-(1 / 2) * (k * Real.log p)) := by
  have hE : Real.exp (Real.log p / 2) = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [one_div, ← hE, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **`k` windings of a prime reach the touching angle of the level `p^k`**: `k · ½ log p = ½ log(p^k)`, the half-width
of a window of level `p^k`, the level at which the prime power `p^k` enters the prime side. -/
theorem winding_touch (p : ℝ) (k : ℕ) : (k : ℝ) * (Real.log p / 2) = Real.log (p ^ k) / 2 := by
  rw [Real.log_pow]
  ring

/-- **The prime is the ratio of the two surface gravities**: for the Kerr black hole of the rung of `p`
(`M = (p + 1)/4`, `a = √p/2`), `κ₋/κ₊ = p`, so the frequency `log p` of the prime's loop is `log(κ₋/κ₊)`. -/
theorem prime_is_kappa_ratio {p : ℝ} (hp : 1 < p) :
    RH.KerrComplexTime.km ((p + 1) / 4) (Real.sqrt p / 2) / RH.KerrComplexTime.kp ((p + 1) / 4) (Real.sqrt p / 2)
      = p := by
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have h := RH.Bootstrap.Kerr.rung_horizons hp
  rw [RH.KerrComplexTime.kappa_ratio (RH.Bootstrap.Kerr.rung_subextremal hp) (by linarith), h.1, h.2]
  field_simp

/-- **A prime is not a multiple winding**: a prime is not `m^k` with `k ≥ 2`, so its loop length `log p` is not `k`
windings of a shorter loop. -/
theorem prime_not_winding {p : ℕ} (hp : p.Prime) {m k : ℕ} (hk : 2 ≤ k) : p ≠ m ^ k := by
  intro h
  have hm : m ∣ p := by
    rw [h]
    exact dvd_pow_self m (by omega)
  rcases (Nat.dvd_prime hp).mp hm with h1 | h1
  · rw [h1, one_pow] at h
    exact hp.ne_one h
  · rw [h1] at h
    have h2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have h3 : p < p ^ 2 := by nlinarith [hp.two_le]
    omega

/-- **The fold and the twist act on the angle, not on the frequency**: the Poisson kernel of a prime is even in the
angle, `poissonK r (−θ) = poissonK r θ`; the frequency `log p` in `θ = τ log p` is untouched. -/
theorem poissonK_neg (r θ : ℝ) : poissonK r (-θ) = poissonK r θ := by
  unfold poissonK
  rw [Real.cos_neg]

/-- **Winding multiplies the dimension.** The `k`-th power of `p^{−w}` at the point `w = D/4 + iτ` of the corner line of
rung `D` is `p^{−w'}` at `w' = (kD)/4 + i·kτ`, on the corner line of rung `kD`: `k` windings on rung `D` are one winding
on rung `kD`.  From the photon rung `D = 4`, two windings are rung 8; from the critical line `D = 2`, `k` windings are
rung `2k`. -/
theorem winding_mul (p : ℂ) (D τ : ℝ) (k : ℕ) :
    (p ^ (-((D : ℂ) / 4 + (τ : ℂ) * Complex.I))) ^ k
      = p ^ (-((((k : ℝ) * D : ℝ) : ℂ) / 4 + (((k : ℝ) * τ : ℝ) : ℂ) * Complex.I)) := by
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

end RH.Bootstrap.Winding

#print axioms RH.Bootstrap.Winding.winding_rung
#print axioms RH.Bootstrap.Winding.loop_boltzmann
#print axioms RH.Bootstrap.Winding.winding_touch
#print axioms RH.Bootstrap.Winding.prime_is_kappa_ratio
#print axioms RH.Bootstrap.Winding.prime_not_winding
#print axioms RH.Bootstrap.Winding.poissonK_neg
#print axioms RH.Bootstrap.Winding.winding_mul
