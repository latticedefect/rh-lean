import OAI.Bridge.ForceHalf
import OAI.Bridge.GeneralRowNorm
import OAI.Bridge.HalfFill
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# The quadratic swing: OpenAI's architecture on quadratic symbols (2026-10-20)

OpenAI's low side is `θ ≥ 1 − z₀·h + b/12 + penalties`, with theta gain `z₀ = 1/6` from the
pole of `ζ_F(6z)` (sextic symbols). With quadratic symbols (the double cover, classical theta) the
gain is `z₀ = 1/2`.

Proved here (standard axioms):
* `quadratic_low_wall`: with `z₀ = 1/2` and the corrected penalties (long-dual `(M+ℓ−1)/2`,
  row norm `(1+3ℓ−2M)/8`), every admissible geometry has `θ ≥ 23/40`.
* `quadratic_low_attained`: `23/40` is attained at `l_x = 13/40`, `l_y = 19/40`, `ℓ = 1/5`,
  `h = 7/8`, `b = 3/20`, with `M + ℓ = 1`. That is exactly `GeneralRowNorm`'s hypothesis, so its
  row-norm bound applies there (`quadratic_row_norm`). The Mellin offset is `c = −2/5`.

The contract `UniformCommonProbeAt (23/40) (−2/5)` is split into named pieces (`quadratic_contract`):
* mask and Euler clauses: **filled** with `χ = η` and `H = 1` (`HalfFill.contract_of_probePair`);
* `quadraticProbe`, `quadratic_probe_low` (`O(x^{7/40+ω})`), `quadratic_probe_high` (against the
  `H = 1` signal): **open** (`sorry`).

Why `H = 1` only moves the difficulty (`coordRn`, `quadratic_defect_not_summable`). With `n`-th
power symbols the completion coordinate is `R = A·Q^{n/2+1−nx−nz}` (OpenAI's `coordR` is `n = 6`,
`coordRn_six`). At the principal point `z = 1/n` it has size `Q^{n/2−nσ}`, and `∑_p p^{n/2−nσ}`
diverges for `σ ≤ 1/2 + 1/n`. OpenAI's correction therefore converges only for `σ > 2/3` at `n = 6`,
and a quadratic probe's natural correction only for `σ > 1`. The high bound against the `H = 1`
signal must absorb that factor, the Euler product of `L(2s − 1, η²)`.

`zeta_ne_zero_quadratic_swing`: with the open pieces, `ζ(s) ≠ 0` for `Re s > 3/4`. The `3/4` target
is set by the natural probe's `L(2s − 1, η²)`; the low side has room down to `23/40`
(`quadratic_probe_low` is stated at the sharp `7/40`, and `quadratic_probe_low_34` follows).
-/

namespace OAI.Bridge.QuadraticSwing

open Bridge.ForceHalf

/-- **The quadratic low-side wall.** -/
theorem quadratic_low_wall {θ lx ly ell : ℝ}
    (_hb : 0 ≤ ly - lx) (hgram : 11 * (ly - lx) / 6 ≤ ly - ell) (_hM : 2 * ell ≤ lx + ly)
    (_hlx : ell ≤ lx) (_hell : 0 ≤ ell)
    (hbase : 1 - (1 + ell - lx) / 2 + (ly - lx) / 12 ≤ θ)
    (hrow : 1 - (1 + ell - lx) / 2 + (ly - lx) / 12 + (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ θ)
    (hlong : 1 - (1 + ell - lx) / 2 + (ly - lx) / 12 + (lx + ly + ell - 1) / 2 ≤ θ) :
    23 / 40 ≤ θ := by
  linarith

/-- `23/40` is attained, with `M + ℓ = 1` and the Mellin offset `c = l_x/2 − 1 + h/2 = −2/5`. -/
theorem quadratic_low_attained :
    let lx : ℝ := 13 / 40
    let ly : ℝ := 19 / 40
    let ell : ℝ := 1 / 5
    1 - (1 + ell - lx) / 2 + (ly - lx) / 12 = 23 / 40 ∧
      (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ 0 ∧ lx + ly + ell = 1 ∧
      11 * (ly - lx) / 6 ≤ ly - ell ∧ lx / 2 - 1 + (1 + ell - lx) / 2 = -2 / 5 ∧
      lx / 2 + (ly - lx) / 12 = 23 / 40 - 2 / 5 := by
  norm_num

/-- At the quadratic geometry `M + ℓ = 1`, so OpenAI's row-norm core in general form applies. -/
theorem quadratic_row_norm (d ell₀ O₀ H A₀ N₀ S₀ B₀ za v ell el θ ε : ℝ)
    (hd : 0 ≤ d) (hε : 0 ≤ ε) (hO : -ε ≤ O₀) (hH : H ≤ (4 / 5 - 2 * d) - O₀ + ε)
    (hA : 2 * A₀ ≤ O₀ + ε) (hN : 0 ≤ N₀) (hNA : N₀ ≤ A₀) (hS : 0 ≤ S₀) (hB : 0 ≤ B₀)
    (hell : ell₀ ≤ 1 / 5 - d + ε) (hz : za ≤ ell₀ + ε) (hv : -ε ≤ v) (hl : -ε ≤ ell)
    (he : -ε ≤ el) (hθ : |θ| ≤ ε)
    (hret : v + 3 * ell + el ≤ 2 * H + 2 * A₀ + 2 * za - 1 - ell₀ - θ - N₀ - 3 * B₀ + ε) :
    SevenEighths.InverseTerminalWidths.reflectedExponent O₀ H S₀ B₀ za v ell el
      (2 * H + 2 * A₀ + 2 * za - 1 - ell₀ - θ - N₀ - 3 * B₀) ≤
      (4 / 5 - 2 * d) + max 0 ((1 + 3 * (1 / 5 - d) - 2 * (4 / 5 - 2 * d)) / 4) + 40 * ε :=
  GeneralRowNorm.general_reflected_exponent (4 / 5) (1 / 5) d ell₀ O₀ H A₀ N₀ S₀ B₀ za v ell el
    θ ε (by norm_num) hd hε hO hH hA hN hNA hS hB hell hz hv hl he hθ hret

/-! ## The contract, split -/

open SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal Bridge.HalfFill

/-- **Open.** The quadratic (double-cover) probe, normalized like OpenAI's `J_II`. Not built. -/
noncomputable def quadraticProbe : Character → ℝ → ℂ := sorry

/-- **Open.** Low bound of the quadratic probe: `O(x^{C(23/40)+ω})`, `C(s) = s − 2/5`. -/
theorem quadratic_probe_low (ω : ℝ) (_hω : 0 < ω) (η : Character) :
    quadraticProbe η =O[Filter.atTop] (fun x : ℝ => x ^ ((23 / 40 : ℝ) + -2 / 5 + ω)) := by
  sorry

/-- **Open.** High bound of the quadratic probe against the `H = 1` signal of `1/L(s, η)`. -/
theorem quadratic_probe_high : ∃ σ : ℝ, 0 < σ ∧ ∀ η : Character,
    (fun x => quadraticProbe η x - signal η (fun _ => (1 : ℂ)) (-2 / 5) x) =O[Filter.atTop]
      (fun x : ℝ => x ^ (beta + -2 / 5 - σ)) := by
  sorry

/-- The `θ = 3/4` low bound follows from the sharp `7/40` one: `x^{7/40+ω} ≤ x^{7/20+ω}` for `x ≥ 1`. -/
theorem quadratic_probe_low_34 (ω : ℝ) (hω : 0 < ω) (η : Character) :
    quadraticProbe η =O[Filter.atTop] (fun x : ℝ => x ^ ((3 / 4 : ℝ) + -2 / 5 + ω)) := by
  refine (quadratic_probe_low ω hω η).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have h0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _),
    abs_of_nonneg (Real.rpow_nonneg h0 _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

/-- **The contract at `θ = 3/4`.** Mask and Euler clauses are filled (`χ = η`, `H = 1`); the probe and
its two bounds are the named open pieces above. -/
theorem quadratic_contract : UniformCommonProbeAt (3 / 4) (-2 / 5) := by
  intro hβ
  obtain ⟨σ, hσ, hhigh⟩ := quadratic_probe_high
  refine ⟨(beta - 3 / 4) / 2, σ, by linarith, by linarith, hσ, ?_⟩
  apply contract_of_probePair
  intro η _hp
  exact ⟨quadraticProbe η, quadratic_probe_low_34 _ (by linarith) η, hhigh η⟩

/-! ## The low bound: Cauchy–Schwarz from the two energies

OpenAI's low estimate is `Q^{−1/2}·|∑_m A_m B_m|` after the low separation, with `A` the additive
(Gauss-sum) polynomial and `B` the completed row. At the quadratic geometry `Q = Z^{4/5}`,
`Y = Z^{19/40}`, `P_a = Z^{3/20}`, the Gram bound gives `∑|A|² ≤ (Q/Y)P_a^{1/6}Z^ε` and the row norm
(`quadratic_row_norm`, `M + ℓ = 1`) gives `∑|B|² ≤ Z^{4/5+ε}`. Cauchy–Schwarz then gives `Z^{7/40+ε}`.
-/

/-- **Low bound from the two energies.** -/
theorem low_bound_of_energies {ι : Type*} (s : Finset ι) (A B : ι → ℂ) (Z ε : ℝ) (hZ : 1 ≤ Z)
    (hA : ∑ i ∈ s, ‖A i‖ ^ 2 ≤ Z ^ ((4 : ℝ) / 5 - 19 / 40 + 1 / 40 + ε))
    (hB : ∑ i ∈ s, ‖B i‖ ^ 2 ≤ Z ^ ((4 : ℝ) / 5 + ε)) :
    Z ^ (-(2 : ℝ) / 5) * ‖∑ i ∈ s, A i * B i‖ ≤ Z ^ ((7 : ℝ) / 40 + ε) := by
  have hZ0 : 0 < Z := by linarith
  set N := ‖∑ i ∈ s, A i * B i‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have h1 : N ≤ ∑ i ∈ s, ‖A i‖ * ‖B i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => norm_mul _ _)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖A i‖) (fun i => ‖B i‖)
  have hS0 : 0 ≤ ∑ i ∈ s, ‖A i‖ * ‖B i‖ := Finset.sum_nonneg (fun i _ => by positivity)
  have hNsq : N ^ 2 ≤ Z ^ ((4 : ℝ) / 5 - 19 / 40 + 1 / 40 + ε) * Z ^ ((4 : ℝ) / 5 + ε) := by
    calc N ^ 2 ≤ (∑ i ∈ s, ‖A i‖ * ‖B i‖) ^ 2 := pow_le_pow_left₀ hN0 h1 2
      _ ≤ (∑ i ∈ s, ‖A i‖ ^ 2) * ∑ i ∈ s, ‖B i‖ ^ 2 := h2
      _ ≤ _ := mul_le_mul hA hB (Finset.sum_nonneg (fun i _ => by positivity)) (by positivity)
  have hsq : ∀ a : ℝ, (Z ^ a) ^ 2 = Z ^ (2 * a) := fun a => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; norm_num; ring_nf
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow, hsq, hsq]
  calc Z ^ (2 * (-(2 : ℝ) / 5)) * N ^ 2
      ≤ Z ^ (2 * (-(2 : ℝ) / 5)) * (Z ^ ((4 : ℝ) / 5 - 19 / 40 + 1 / 40 + ε) * Z ^ ((4 : ℝ) / 5 + ε)) :=
        mul_le_mul_of_nonneg_left hNsq (by positivity)
    _ = Z ^ (2 * ((7 : ℝ) / 40 + ε)) := by
        rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]; congr 1; ring

/-! ## Why `H = 1` only moves the difficulty -/

/-- The completion coordinate for `n`-th power symbols. -/
noncomputable def coordRn (n : ℕ) (Q : ℝ) (A x z : ℂ) : ℂ :=
  A * (Q : ℂ) ^ ((n : ℂ) / 2 + 1 - n * x - n * z)

/-- OpenAI's sextic coordinate is the case `n = 6`. -/
theorem coordRn_six (Q : ℝ) (A x z : ℂ) :
    coordRn 6 Q A x z = SevenEighths.ProbeEuler.coordR Q A x z := by
  unfold coordRn SevenEighths.ProbeEuler.coordR
  congr 2
  push_cast
  ring

/-- At the principal point `z = 1/n`, `‖R‖ = ‖A‖ · Q^{n/2 − n·Re x}`. -/
theorem coordRn_principal_norm (n : ℕ) (hn : 0 < n) (Q : ℝ) (hQ : 0 < Q) (A x : ℂ) :
    ‖coordRn n Q A x (1 / n)‖ = ‖A‖ * Q ^ ((n : ℝ) / 2 - n * x.re) := by
  unfold coordRn
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  congr 2
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (n : ℂ) * (1 / n) = 1 := by field_simp
  rw [this]
  simp [Complex.sub_re, Complex.add_re, Complex.div_re, Complex.mul_re]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- **The local defect diverges for `σ ≤ 1/2 + 1/n`.** On rational primes,
`∑_p p^{n/2 − nσ}` is not summable: it dominates `∑_p 1/p`. -/
theorem defect_not_summable (n : ℕ) (σ : ℝ) (hσ : (n : ℝ) * σ ≤ (n : ℝ) / 2 + 1) :
    ¬ Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ ((n : ℝ) / 2 - n * σ)) := by
  intro hsum
  apply Nat.Primes.not_summable_one_div
  refine hsum.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
  have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt.le
  have hle : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ ((p : ℕ) : ℝ) ^ ((n : ℝ) / 2 - n * σ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  rw [Real.rpow_neg_one] at hle
  simpa [one_div] using hle

/-- **Quadratic case.** For `n = 2` the defect diverges at every `σ ≤ 1`. -/
theorem quadratic_defect_not_summable (σ : ℝ) (hσ : σ ≤ 1) :
    ¬ Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ ((2 : ℝ) / 2 - 2 * σ)) := by
  have h := defect_not_summable 2 σ (by push_cast; linarith)
  simpa using h

/-- **The swing at `3/4`.** With the quadratic contract, `ζ(s) ≠ 0` for `Re s > 3/4`. -/
theorem zeta_ne_zero_quadratic_swing (s : ℂ) (hs : (3 / 4 : ℝ) < s.re) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_at (by norm_num) (by norm_num) quadratic_contract s hs

end OAI.Bridge.QuadraticSwing

#print axioms OAI.Bridge.QuadraticSwing.quadratic_low_wall
#print axioms OAI.Bridge.QuadraticSwing.quadratic_low_attained
#print axioms OAI.Bridge.QuadraticSwing.quadratic_row_norm
#print axioms OAI.Bridge.QuadraticSwing.quadratic_probe_low_34
#print axioms OAI.Bridge.QuadraticSwing.low_bound_of_energies
#print axioms OAI.Bridge.QuadraticSwing.quadratic_contract
#print axioms OAI.Bridge.QuadraticSwing.coordRn_six
#print axioms OAI.Bridge.QuadraticSwing.coordRn_principal_norm
#print axioms OAI.Bridge.QuadraticSwing.defect_not_summable
#print axioms OAI.Bridge.QuadraticSwing.quadratic_defect_not_summable
#print axioms OAI.Bridge.QuadraticSwing.zeta_ne_zero_quadratic_swing
