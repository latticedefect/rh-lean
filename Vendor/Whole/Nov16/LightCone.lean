-- VENDORED from intake/raw/plans_2026-11-16/thesis_holonomy/LightCone.lean@1493f853f (whole file, sealed as it is; source sha256 d7264ef38dff50e1e37a981253e25f149ad8a6881a232407208e06a5cd048af5): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Theorems.Thm_RH_ConnesVS_theorem_6_1

/-!
# The light cone of the Hecke factor: boosts, the rest frame, and the zeros of Theorem 6.1

At a prime `p` the Hecke factor of a mode with spectral parameter `s` has the two roots (horizons) `p^(s−1)` and
`p^(−s)`, with product `1/p`. In light-cone coordinates `u = p^(s−½)`, `v = p^(½−s)`, so that `uv = 1`, a shift of
`Re s` by `θ / log p` is the boost `u ↦ e^θ u`, `v ↦ e^(−θ) v`, the invariant mass is `1`, and the energy is
`(u + v)/2 = (p^s + p^(1−s)) / (2√p)`.

* For real `σ` the energy is `cosh((σ − ½) log p)`: it is at least the mass, with equality exactly in the rest frame
  `σ = ½` (`lam_real_eq_cosh`, `rest_frame`).
* For complex `s`, `Re s = ½` exactly when the eigenvalue `p^s + p^(1−s)` is real with square at most `4p`: the mode
  is confined to the inside of the light cone, with no boost (`re_half_iff_confined`).
* The covering step of the mass-gap argument, in the plane: a momentum of the closed forward cone, the light cone
  included, with invariant mass below `Δ` is carried by a boost to energy below `Δ` (`lightCone_cover`).

Doors: `rh_iff_zeros_confined`, on the Kerr / scattering route (RH said per zero: every nontrivial zero is confined at
the place 2); and `connes_zeros_confined`, on the Connes–van Suijlekom route (`RH.ConnesVS.theorem_6_1` composed with
the light cone: under its hypotheses every zero of the ground state's transform is confined at every prime).
-/

namespace RH.LightCone

open Real

/-- The eigenvalue `p^s + p^(1−s)` of the mode with spectral parameter `s` at `p`. On the Kerr / scattering and
Connes–van Suijlekom routes (the doors `rh_iff_zeros_confined` and `connes_zeros_confined`). -/
noncomputable def lam (p : ℝ) (s : ℂ) : ℂ := (p : ℂ) ^ s + (p : ℂ) ^ (1 - s)

/-- For `p > 0` and `s = σ + iτ`, the real and imaginary parts of `p^s` are `e^(σ log p) cos(τ log p)` and
`e^(σ log p) sin(τ log p)`. On the Kerr / scattering and Connes–van Suijlekom routes (the doors
`rh_iff_zeros_confined` and `connes_zeros_confined`). -/
lemma cpow_re_im {p : ℝ} (hp : 0 < p) (s : ℂ) :
    ((p : ℂ) ^ s).re = Real.exp (Real.log p * s.re) * Real.cos (Real.log p * s.im) ∧
    ((p : ℂ) ^ s).im = Real.exp (Real.log p * s.re) * Real.sin (Real.log p * s.im) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.ofReal_log hp.le, Complex.exp_re, Complex.exp_im]
  simp

/-- The real and imaginary parts of the eigenvalue: for `p > 0` and `s = σ + iτ`, with `A = p^σ`, `B = p^(1−σ)` and
`φ = τ log p`, `p^s + p^(1−s) = (A + B) cos φ + i (A − B) sin φ`. On the Kerr / scattering and Connes–van Suijlekom
routes (the doors `rh_iff_zeros_confined` and `connes_zeros_confined`). -/
lemma lam_re_im {p : ℝ} (hp : 0 < p) (s : ℂ) :
    (lam p s).re = (Real.exp (Real.log p * s.re) + Real.exp (Real.log p * (1 - s.re))) *
        Real.cos (Real.log p * s.im) ∧
    (lam p s).im = (Real.exp (Real.log p * s.re) - Real.exp (Real.log p * (1 - s.re))) *
        Real.sin (Real.log p * s.im) := by
  obtain ⟨a1, a2⟩ := cpow_re_im hp s
  obtain ⟨b1, b2⟩ := cpow_re_im hp (1 - s)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, mul_neg,
    Real.cos_neg, Real.sin_neg] at b1 b2
  unfold lam
  rw [Complex.add_re, Complex.add_im, a1, a2, b1, b2]
  constructor <;> ring

/-- **Confined to the light cone exactly on the critical line.** For any real `p > 1`, `Re s = ½` iff the eigenvalue
`p^s + p^(1−s)` is real and its square is at most `4p`. On the Kerr / scattering and Connes–van Suijlekom routes (the
doors `rh_iff_zeros_confined` and `connes_zeros_confined`). -/
theorem re_half_iff_confined {p : ℝ} (hp : 1 < p) (s : ℂ) :
    s.re = 1 / 2 ↔ (lam p s).im = 0 ∧ (lam p s).re ^ 2 ≤ 4 * p := by
  have hp0 : 0 < p := by linarith
  have hL : 0 < Real.log p := Real.log_pos hp
  obtain ⟨hre, him⟩ := lam_re_im hp0 s
  set A := Real.exp (Real.log p * s.re) with hA
  set B := Real.exp (Real.log p * (1 - s.re)) with hB
  have hAB : A * B = p := by
    rw [hA, hB, ← Real.exp_add, show Real.log p * s.re + Real.log p * (1 - s.re) = Real.log p by ring,
      Real.exp_log hp0]
  have hA0 : 0 < A := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have hEq : A = B ↔ s.re = 1 / 2 := by
    rw [hA, hB, Real.exp_eq_exp]
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; ring
  constructor
  · intro h
    have hab : A = B := hEq.mpr h
    refine ⟨by rw [him, hab]; ring, ?_⟩
    have hBB : B * B = p := by rw [← hAB, hab]
    rw [hre, hab, mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr (Real.cos_sq_le_one (Real.log p * s.im))) (mul_pos hB0 hB0).le]
  · rintro ⟨h1, h2⟩
    rw [him] at h1
    rw [hre] at h2
    apply hEq.mp
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · have hc : Real.cos (Real.log p * s.im) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (Real.log p * s.im)
        rw [h] at this; linarith
      have h3 : (A + B) ^ 2 ≤ 4 * (A * B) := by
        have : ((A + B) * Real.cos (Real.log p * s.im)) ^ 2 = (A + B) ^ 2 := by rw [mul_pow, hc, mul_one]
        rw [hAB, ← this]; exact h2
      have h4 : (A - B) ^ 2 ≤ 0 := by nlinarith
      have h5 : (A - B) ^ 2 = 0 := le_antisymm h4 (sq_nonneg _)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5)

/-- **RH, per zero, on the light cone**: RH holds iff every zero `s ≠ 1` of `ζ` that is not a trivial zero
`−2(n + 1)` has its eigenvalue `2^s + 2^(1−s)` at the place 2 real, with square at most `8`. On the Kerr / scattering
route: RH said at each zero, as the Hecke value at the place 2. -/
theorem rh_iff_zeros_confined :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      (lam 2 s).im = 0 ∧ (lam 2 s).re ^ 2 ≤ 4 * 2 := by
  unfold RiemannHypothesis
  constructor
  · intro h s hs hn h1
    exact (re_half_iff_confined (by norm_num) s).mp (h s hs hn h1)
  · intro h s hs hn h1
    exact (re_half_iff_confined (by norm_num) s).mpr (h s hs hn h1)

/-- For `p > 0` and a real spectral parameter `σ`, the energy is the hyperbolic cosine of the rapidity
`(σ − ½) log p`: `p^σ + p^(1−σ) = 2√p · cosh((σ − ½) log p)`. On the light-cone reading of the Kerr / scattering
route (beside the door `rh_iff_zeros_confined`). -/
theorem lam_real_eq_cosh {p : ℝ} (hp : 0 < p) (σ : ℝ) :
    p ^ σ + p ^ (1 - σ) = 2 * √p * Real.cosh ((σ - 1 / 2) * Real.log p) := by
  have hs : √p = Real.exp (Real.log p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; congr 1; ring
  have e1 : Real.exp (Real.log p * σ) = Real.exp (Real.log p / 2) * Real.exp ((σ - 1 / 2) * Real.log p) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (Real.log p * (1 - σ)) =
      Real.exp (Real.log p / 2) * Real.exp (-((σ - 1 / 2) * Real.log p)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, hs, Real.cosh_eq, e1, e2]
  ring

/-- **The rest frame**: for real `σ` and `p > 1` the energy `p^σ + p^(1−σ)` is at least the mass `2√p`, with
equality exactly at `σ = ½`. On the light-cone reading of the Kerr / scattering route (beside the door
`rh_iff_zeros_confined`). -/
theorem rest_frame {p : ℝ} (hp : 1 < p) (σ : ℝ) :
    2 * √p ≤ p ^ σ + p ^ (1 - σ) ∧ (p ^ σ + p ^ (1 - σ) = 2 * √p ↔ σ = 1 / 2) := by
  have hp0 : 0 < p := by linarith
  have hL : 0 < Real.log p := Real.log_pos hp
  have hsq : 0 < √p := Real.sqrt_pos.mpr hp0
  rw [lam_real_eq_cosh hp0 σ]
  constructor
  · nlinarith [Real.one_le_cosh ((σ - 1 / 2) * Real.log p)]
  · constructor
    · intro h
      have hc : Real.cosh ((σ - 1 / 2) * Real.log p) = 1 := by
        have h2 : 2 * √p * Real.cosh ((σ - 1 / 2) * Real.log p) = 2 * √p * 1 := by rw [h]; ring
        exact mul_left_cancel₀ (by positivity) h2
      by_contra hne
      have : (σ - 1 / 2) * Real.log p ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hL.ne'
      exact absurd hc (ne_of_gt (Real.one_lt_cosh.mpr this))
    · intro h; rw [h]; simp

/-- **The covering step in the plane.** For `Δ > 0` and light-cone coordinates `u, v ≥ 0`, with energy `(u + v)/2`
and invariant mass squared `uv`: if `uv < Δ²`, some boost `u ↦ c u`, `v ↦ v / c` with `c > 0` brings the energy
below `Δ`. The light cone `uv = 0` is included. On the light-cone reading of the Connes–van Suijlekom route (beside
the door `connes_zeros_confined`): the covering step of the mass-gap argument. -/
theorem lightCone_cover {Δ u v : ℝ} (hΔ : 0 < Δ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * v < Δ ^ 2) :
    ∃ c : ℝ, 0 < c ∧ (c * u + v / c) / 2 < Δ := by
  rcases hu.eq_or_lt with hu0 | hu0
  · refine ⟨(v + 1) / Δ, by positivity, ?_⟩
    rw [← hu0, mul_zero, zero_add, div_div_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · refine ⟨Δ / u, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hu0.ne', div_div_eq_mul_div]
    have h3 : v * u / Δ < Δ := by
      rw [div_lt_iff₀ hΔ]; nlinarith
    linarith

open RH.ConnesVS Finset Matrix in
/-- **Theorem 6.1 on the light cone.** Take the hypotheses of `RH.ConnesVS.theorem_6_1`, Theorem 6.1 of Connes and
van Suijlekom: a kernel `q` of the special form whose truncations are bounded below by `lam'`, at least `lam' + δ` on
vectors orthogonal to the even square-summable sequence `ξ`, with `ξ` approached by even unit vectors of the
truncations of energy near `lam'`, and the transform `ftl2 ξ` nonzero at some point of the upper half plane. Then
every zero `z` of `ftl2 ξ` gives a mode `s = ½ + i z` confined to the light cone at every `p > 1`: its eigenvalue
`p^s + p^(1−s)` is real with square at most `4p`. On the Connes–van Suijlekom route: Theorem 6.1 composed with the
light cone. -/
theorem connes_zeros_confined {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam' δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam' * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam' + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam' + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 ξ z₁ ≠ 0)
    {p : ℝ} (hp : 1 < p) :
    ∀ z : ℂ, ftl2 ξ z = 0 →
      (lam p (1 / 2 + Complex.I * z)).im = 0 ∧ (lam p (1 / 2 + Complex.I * z)).re ^ 2 ≤ 4 * p := by
  intro z hz
  have hz0 : z.im = 0 := theorem_6_1 hq lam' δ hδ ξ hξ H1 H2 H3 hev hU z hz
  refine (re_half_iff_confined hp _).mp ?_
  simp [hz0]

end RH.LightCone
