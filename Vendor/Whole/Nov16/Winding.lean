-- VENDORED from intake/raw/plans_2026-11-16/modular_bootstrap/Winding.lean@35fe06acc (whole file, sealed as it is; source sha256 70b8730e698c770547242f219a21065a9877ae32509bdbcd50f1ee1a80ee0ac0): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
`RH.Bootstrap.Winding` — the loops of the certificate kernel read as windings: the `k`-th winding of the loop of a prime
on the critical line is the first loop on the corner line of the rung of dimension `2k`; its weight is a Boltzmann
factor with energy `k log p` at inverse temperature `½`; the prime is the ratio of the two surface gravities of the Kerr
black hole of its rung; a prime is not a multiple winding of a shorter loop.
-/
import Mathlib
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov15.WiringPass2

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

/-! ## The two dictionaries are one, and two doors

A prime `p` on the corner line of rung `D` (`Re w = D/4`) has the Poisson radius `p^{−D/4}`, which is the Kerr black hole
of the fold rung `kerrRung p D = 1 + p^{D/2}`.  At `D = 2` this is the rung `p + 1`; `k` windings multiply `D` by `k`
and, equally, raise the level `p` to `p^k`: `kerrRung (p^k) D = kerrRung p (kD)`.  The winding-`k` trace of the two roots
`ℓ^ρ`, `ℓ^{1−ρ}` of a prime is the Hecke value at the level `ℓ^k`. -/

/-- The Kerr rung of the prime `p` on the corner line of rung `D`: the fold rung `1 + p^{D/2}`, whose black hole has
`a/r₊ = p^{−D/4}`. -/
noncomputable def kerrRung (p D : ℝ) : ℝ := 1 + p ^ (D / 2)

/-- On the critical line (`D = 2`) the Kerr rung of `p` is `p + 1`. -/
theorem kerrRung_two (p : ℝ) : kerrRung p 2 = p + 1 := by
  unfold kerrRung
  rw [show (2:ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  ring

/-- **The two dictionaries agree**: the level `p^k` on rung `D` is the level `p` on rung `kD`. -/
theorem kerrRung_pow {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (D : ℝ) : kerrRung (p ^ k) D = kerrRung p (k * D) := by
  unfold kerrRung
  rw [show (k : ℝ) * D / 2 = (k : ℝ) * (D / 2) by ring, Real.rpow_natCast_mul hp]

/-- `k` windings of the critical line at the prime `p` are the Kerr rung `p^k + 1`. -/
theorem kerrRung_winding (p k : ℕ) : kerrRung (p : ℝ) (2 * (k : ℝ)) = ((p ^ k : ℕ) : ℝ) + 1 := by
  unfold kerrRung
  rw [show 2 * (k : ℝ) / 2 = (k : ℝ) by ring, Real.rpow_natCast]
  push_cast
  ring

/-- **The term of a prime on any rung is a Kerr black hole**: for `p > 1` and `D > 0`,
`1 − poissonK(p^{−D/4}, θ) = (r₋ − a cos θ)/(M − a cos θ)` with `M = kerrRung p D / 4`, `a = p^{D/4}/2`. -/
theorem euler_term_rung {p D : ℝ} (hp : 1 < p) (hD : 0 < D) (θ : ℝ) :
    1 - poissonK (p ^ (-(D / 4))) θ
      = (RH.KerrComplexTime.rm (kerrRung p D / 4) (p ^ (D / 4) / 2) - p ^ (D / 4) / 2 * Real.cos θ)
          / (kerrRung p D / 4 - p ^ (D / 4) / 2 * Real.cos θ) := by
  have hp0 : 0 < p := by linarith
  have hP : 1 < p ^ (D / 2) := Real.one_lt_rpow hp (by linarith)
  have hsq : Real.sqrt (p ^ (D / 2)) = p ^ (D / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have hr : 1 / p ^ (D / 4) = p ^ (-(D / 4)) := by rw [Real.rpow_neg hp0.le, one_div]
  have h := RH.Bootstrap.Kerr.euler_term_kerr hP θ
  rw [hsq, hr] at h
  have e : kerrRung p D = p ^ (D / 2) + 1 := by unfold kerrRung; ring
  rw [e]
  exact h

/-- A level `ℓ^k` raised to `ρ` is the `k`-th power of `ℓ^ρ`. -/
theorem cpow_level_pow {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) (ρ : ℂ) :
    ((ℓ ^ k : ℝ) : ℂ) ^ ρ = ((ℓ : ℂ) ^ ρ) ^ k := by
  have hlog : (Complex.log (ℓ : ℂ) * (k : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log hℓ.le]
    simp
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast (ℓ : ℂ) k,
    ← Complex.cpow_mul _ (by rw [hlog]; linarith [Real.pi_pos]) (by rw [hlog]; exact Real.pi_pos.le),
    Complex.cpow_nat_mul]

/-- **Winding `k` is the Hecke value at the level `ℓ^k`**: the trace `(ℓ^ρ)^k + (ℓ^{1−ρ})^k` of `k` windings of the two
roots of the prime `ℓ` is `(ℓ^k)^ρ + (ℓ^k)^{1−ρ}`. -/
theorem hecke_winding {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) (ρ : ℂ) :
    ((ℓ ^ k : ℝ) : ℂ) ^ ρ + ((ℓ ^ k : ℝ) : ℂ) ^ (1 - ρ) = ((ℓ : ℂ) ^ ρ) ^ k + ((ℓ : ℂ) ^ (1 - ρ)) ^ k := by
  rw [cpow_level_pow hℓ, cpow_level_pow hℓ]

/-- **Two copies minus winding two is `2ℓ`**: `(ℓ^ρ + ℓ^{1−ρ})² − ((ℓ^ρ)² + (ℓ^{1−ρ})²) = 2ℓ`: the two configurations
the swap moves each weigh the product of the roots, whatever `ρ` is. -/
theorem hecke_copies_two {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ : ℂ) :
    ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ)) ^ 2 - (((ℓ : ℂ) ^ ρ) ^ 2 + ((ℓ : ℂ) ^ (1 - ρ)) ^ 2) = 2 * (ℓ : ℂ) := by
  have h0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hprod : (ℓ : ℂ) ^ ρ * (ℓ : ℂ) ^ (1 - ρ) = ℓ := by
    rw [← Complex.cpow_add _ _ h0]
    simp
  linear_combination 2 * hprod

/-- If `a > s ≥ b ≥ 0` then `|a^k − b^k|` is not bounded by a multiple of `s^k`. -/
theorem unbounded_winding {a b s C : ℝ} (hs : 0 < s) (ha : s < a) (hb0 : 0 ≤ b) (hbs : b ≤ s)
    (h : ∀ k : ℕ, |a ^ k - b ^ k| ≤ C * s ^ k) : False := by
  have hx : 1 < a / s := (one_lt_div hs).mpr ha
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C + 1) hx
  have hsk : 0 < s ^ k := pow_pos hs k
  have hbk : b ^ k ≤ s ^ k := pow_le_pow_left₀ hb0 hbs k
  have h1 := (abs_le.mp (h k)).2
  rw [div_pow, lt_div_iff₀ hsk] at hk
  nlinarith

/-- **The door of the windings.** If at every nontrivial zero `ρ` there are a level `ℓ > 1` and a constant `C` with
`‖(ℓ^ρ)^k + (ℓ^{1−ρ})^k‖ ≤ C · (√ℓ)^k` for every winding number `k`, then the Riemann hypothesis holds.  The bound is
asked with any constant and no reality, at every winding of one prime; one winding with the sharp constant is
`RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound`. -/
theorem riemannHypothesis_of_winding_bound
    (h : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ C : ℝ, ∀ k : ℕ,
      ‖((ℓ : ℂ) ^ ρ) ^ k + ((ℓ : ℂ) ^ (1 - ρ)) ^ k‖ ≤ C * Real.sqrt ℓ ^ k) :
    _root_.RiemannHypothesis := by
  refine RH.Counting.D.rh_iff_strip.mpr fun ρ hρ => ?_
  obtain ⟨ℓ, hℓ, C, hC⟩ := h ρ hρ
  have hℓ0 : 0 < ℓ := by linarith
  have ha : ‖(ℓ : ℂ) ^ ρ‖ = ℓ ^ ρ.re := Complex.norm_cpow_eq_rpow_re_of_pos hℓ0 ρ
  have hb : ‖(ℓ : ℂ) ^ (1 - ρ)‖ = ℓ ^ (1 - ρ.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hℓ0]
    simp
  have hs : Real.sqrt ℓ = ℓ ^ ((1:ℝ) / 2) := Real.sqrt_eq_rpow ℓ
  have hsp : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have key : ∀ k : ℕ, |(ℓ ^ ρ.re) ^ k - (ℓ ^ (1 - ρ.re)) ^ k| ≤ C * Real.sqrt ℓ ^ k := by
    intro k
    refine le_trans ?_ (hC k)
    have h1 := abs_norm_sub_norm_le (((ℓ : ℂ) ^ ρ) ^ k) (-(((ℓ : ℂ) ^ (1 - ρ)) ^ k))
    rw [norm_neg, norm_pow, norm_pow, ha, hb, sub_neg_eq_add] at h1
    exact h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine unbounded_winding (a := ℓ ^ (1 - ρ.re)) (b := ℓ ^ ρ.re) hsp ?_ (Real.rpow_nonneg hℓ0.le _) ?_
      (fun k => by rw [abs_sub_comm]; exact key k)
    · rw [hs]; exact Real.rpow_lt_rpow_of_exponent_lt hℓ (by linarith)
    · rw [hs]; exact Real.rpow_le_rpow_of_exponent_le hℓ.le (by linarith)
  · refine unbounded_winding (a := ℓ ^ ρ.re) (b := ℓ ^ (1 - ρ.re)) hsp ?_ (Real.rpow_nonneg hℓ0.le _) ?_ key
    · rw [hs]; exact Real.rpow_lt_rpow_of_exponent_lt hℓ (by linarith)
    · rw [hs]; exact Real.rpow_le_rpow_of_exponent_le hℓ.le (by linarith)

/-- **RH iff the windings are bounded**: RH iff at every nontrivial zero some level `ℓ > 1` has its winding traces
bounded by a multiple of `(√ℓ)^k`. -/
theorem rh_iff_winding_bound :
    _root_.RiemannHypothesis ↔ ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ C : ℝ, ∀ k : ℕ,
      ‖((ℓ : ℂ) ^ ρ) ^ k + ((ℓ : ℂ) ^ (1 - ρ)) ^ k‖ ≤ C * Real.sqrt ℓ ^ k := by
  refine ⟨fun hRH ρ hρ => ⟨2, by norm_num, 2, fun k => ?_⟩, riemannHypothesis_of_winding_bound⟩
  have hre := RH.Counting.D.rh_iff_strip.mp hRH ρ hρ
  have hre' : (1 - ρ).re = 1 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hre]
    norm_num
  have ha : ‖((2:ℝ) : ℂ) ^ ρ‖ = Real.sqrt 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), hre, Real.sqrt_eq_rpow]
  have hb : ‖((2:ℝ) : ℂ) ^ (1 - ρ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), hre', Real.sqrt_eq_rpow]
  calc ‖(((2:ℝ) : ℂ) ^ ρ) ^ k + (((2:ℝ) : ℂ) ^ (1 - ρ)) ^ k‖
      ≤ ‖(((2:ℝ) : ℂ) ^ ρ) ^ k‖ + ‖(((2:ℝ) : ℂ) ^ (1 - ρ)) ^ k‖ := norm_add_le _ _
    _ = 2 * Real.sqrt 2 ^ k := by rw [norm_pow, norm_pow, ha, hb]; ring

/-- **The same door at the levels `ℓ^k`**: if at every nontrivial zero some `ℓ > 1` has Hecke values
`(ℓ^k)^ρ + (ℓ^k)^{1−ρ}` bounded by a multiple of `(√ℓ)^k` at every prime-power level `ℓ^k`, RH holds. -/
theorem riemannHypothesis_of_power_levels_hecke
    (h : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ C : ℝ, ∀ k : ℕ,
      ‖((ℓ ^ k : ℝ) : ℂ) ^ ρ + ((ℓ ^ k : ℝ) : ℂ) ^ (1 - ρ)‖ ≤ C * Real.sqrt ℓ ^ k) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_winding_bound fun ρ hρ => ?_
  obtain ⟨ℓ, hℓ, C, hC⟩ := h ρ hρ
  refine ⟨ℓ, hℓ, C, fun k => ?_⟩
  rw [← hecke_winding (by linarith)]
  exact hC k

/-- **The level door at the Kerr rungs of the windings**: photon-free positivity at the Kerr rung `kerrRung p (2k)` of
every winding `k ≥ 1` of every prime `p`, with the free steps, gives RH.  This is
`RH.WiringPass.riemannHypothesis_of_prime_power_levels` read in the winding dictionary. -/
theorem riemannHypothesis_of_winding_levels
    (hP : ∀ p k : ℕ, Nat.Prime p → k ≠ 0 → RH.Thesis.Transfer.PFLevel (kerrRung (p : ℝ) (2 * (k : ℝ))))
    (hF : ∀ n : ℕ, 2 ≤ n → ¬IsPrimePow n → RH.Plans.WidenPrime.FreeStep n) : _root_.RiemannHypothesis :=
  RH.WiringPass.riemannHypothesis_of_prime_power_levels
    (fun p k hp hk => by
      have h := hP p k hp hk
      rwa [kerrRung_winding] at h) hF

end RH.Bootstrap.Winding

#print axioms RH.Bootstrap.Winding.winding_rung
#print axioms RH.Bootstrap.Winding.loop_boltzmann
#print axioms RH.Bootstrap.Winding.winding_touch
#print axioms RH.Bootstrap.Winding.prime_is_kappa_ratio
#print axioms RH.Bootstrap.Winding.prime_not_winding
#print axioms RH.Bootstrap.Winding.poissonK_neg
#print axioms RH.Bootstrap.Winding.winding_mul
#print axioms RH.Bootstrap.Winding.kerrRung_two
#print axioms RH.Bootstrap.Winding.kerrRung_pow
#print axioms RH.Bootstrap.Winding.kerrRung_winding
#print axioms RH.Bootstrap.Winding.euler_term_rung
#print axioms RH.Bootstrap.Winding.cpow_level_pow
#print axioms RH.Bootstrap.Winding.hecke_winding
#print axioms RH.Bootstrap.Winding.hecke_copies_two
#print axioms RH.Bootstrap.Winding.unbounded_winding
#print axioms RH.Bootstrap.Winding.riemannHypothesis_of_winding_bound
#print axioms RH.Bootstrap.Winding.rh_iff_winding_bound
#print axioms RH.Bootstrap.Winding.riemannHypothesis_of_power_levels_hecke
#print axioms RH.Bootstrap.Winding.riemannHypothesis_of_winding_levels
