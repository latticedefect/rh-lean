import Mathlib
import BrandtBridge.StripLevel

/-!
# The dual's vanishing window turns the level's conductor `q` into `q/N₀ ≈ |D|` (2026-10-24 night)

For a `StripLevel T` (the η row at Brandt level `p`, `D = −108`) the Fricke identity gives the completed function's
symmetry `Λ_S(s) = −Λ_D(2 − s)` (here `Λ_S = completed S D q`, `Λ_D = completed D S q`), and on `Re s < −1/2` the dual
side has an absolutely convergent Dirichlet series. The dual coefficients vanish below the window, `D n = 0` for
`n < N`; let `N₀` be the first index with `D N₀ ≠ 0` (so `N ≤ N₀`). The level's evolution then factors as
`F(s) = −(D N₀ / (c · N₀)) · ((q/N₀) / (4π²))^{1−s} · Γ(2−s)/Γ(s) · (1 + R(2−s))`,
`R(w) := Σ_{n > N₀} (D n / D N₀) · (n/N₀)^{−w}` (`F_eq_conductor_form`).

**The conductor factor is `(q/N₀)^{1−s}`, not `q^{1−s}`**: the dual's vanishing window turns the level's conductor `q`
into `q/N₀ ≈ |D| = 108`. The Gamma pair is `Γ(2−s)/Γ(s) = (1−s)·Γ(1−s)/Γ(s)` (`gamma_pair_shift`), one factor
`(1 − s)` more than `L(η)`'s `Γ(1−s)/Γ(s)`.

Sage (`research/sage_2026-10-24/level_explicit/RESULTS.md`): `N₀ = N + 1 = 47, 186, 464` at `p = 5003, 20021, 50021`;
`log N₀ = log(p/108) + 0.0145 / 0.0033 / 0.0018`; effective conductor `106.4 / 107.6 / 107.8`; the η level's zero count
matches conductor 108.

**The one thing NOT proved here (open item):** that `1 + R(2−s)` has the properties that make the level's explicit
formula equal `L(η)`'s term by term. Numerically its logarithmic derivative supplies `Γ(1−s)/Γ(2−s)` and a second copy
of `L(η)`'s comb. Nothing in this file asserts that; `R` is only defined and the factorization proved.

Items: `theta_dual_fricke`, `completed_swap`, `completed_dual_eq_LSeries`, `F_eq_dual_LSeries`,
`LSeries_dual_factor`, `F_eq_conductor_form`, `gamma_pair_shift`, `window_le_N₀`.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.CMStrip
open Bridge.CMWindow Theta

variable {T : StripTarget}

/-- **Item 1.** The Fricke identity read for the dual: `θ_D(1/y) = −y² θ_S(y)`. -/
theorem theta_dual_fricke (L : StripLevel T) {y : ℝ} (hy : 0 < y) :
    theta L.D L.q (1 / y) = -((y : ℂ) ^ 2) * theta L.coeff L.q y := by
  have h := L.fricke (1 / y) (one_div_pos.mpr hy)
  rw [one_div_one_div] at h
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h2 : theta L.D L.q (1 / y) = -((y : ℂ) ^ 2) * theta L.coeff L.q y := by
    have : theta L.coeff L.q y = -(((1 / y : ℝ) : ℂ) ^ 2) * theta L.D L.q (1 / y) := h
    rw [this]
    push_cast
    field_simp
  exact h2

/-- Generic swap: `completed D S q (2 − s) = −completed S D q s` (pure algebra of the two integrals). -/
lemma completed_swap_gen (S D : ℕ → ℂ) (q : ℝ) (s : ℂ) :
    completed S D q s = -completed D S q (2 - s) := by
  unfold completed
  have h1 : (2 : ℂ) - s - 1 = 1 - s := by ring
  have h2 : (1 : ℂ) - (2 - s) = s - 1 := by ring
  rw [h1, h2]
  ring

/-- **Item 2.** `Λ_S(s) = −Λ_D(2 − s)`. -/
theorem completed_swap (L : StripLevel T) (s : ℂ) :
    completed L.coeff L.D L.q s = -completed L.D L.coeff L.q (2 - s) :=
  completed_swap_gen _ _ _ s

lemma sqrt_div_cpow_eq {q : ℝ} (hq : 0 < q) (w : ℂ) :
    (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ^ w = (((2 * π / Real.sqrt q : ℝ) : ℂ)) ^ (-w) := by
  have hρ : 0 < 2 * π / Real.sqrt q := Theta.ThetaAux.rate_pos hq
  have h1 : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) = (((2 * π / Real.sqrt q : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, inv_div]
  rw [h1, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hρ.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg]

/-- **Item 3.** On `Re s < −1/2` the completed function is the dual's Dirichlet series. -/
theorem completed_dual_eq_LSeries (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2) :
    completed L.coeff L.D L.q s =
      -((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ (2 - s)) * Complex.Gamma (2 - s) *
        LSeries L.D (2 - s)) := by
  have hs2 : 5 / 2 < (2 - s).re := by simp; linarith
  have hsplit := (Theta.ThetaAux.mellin_theta_split (S := L.D) (D := L.coeff) L.q_pos L.dual_bound
    L.norm_coeff_le (fun y hy => theta_dual_fricke L hy) (2 - s)).2
  have hE := Theta.ThetaAux.mellin_theta_eq L.dual_bound L.q_pos hs2
  rw [completed_swap, ← hsplit, hE, sqrt_div_cpow_eq L.q_pos]
  ring

/-- **Item 4.** `F` on `Re s < −1/2`, from the dual's Dirichlet series. -/
theorem F_eq_dual_LSeries (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) :
    L.F s = -L.c⁻¹ * ((Real.sqrt L.q / (2 * π) : ℂ)) ^ (2 - 2 * s) * Complex.Gamma (2 - s) /
      Complex.Gamma s * LSeries L.D (2 - s) := by
  have hA : 0 < Real.sqrt L.q / (2 * π) := by
    have := Real.sqrt_pos.mpr L.q_pos
    positivity
  have hAc : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hA.ne'
  have hAs : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hAc
  have hc := L.c_ne
  have hcast : ((Real.sqrt L.q / (2 * π) : ℂ)) = (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) := by
    push_cast; rfl
  have hpow : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - 2 * s) =
      (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - s) / (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s := by
    rw [← Complex.cpow_sub _ _ hAc]; congr 1; ring
  unfold StripLevel.F
  rw [completed_dual_eq_LSeries L hs, hcast, hpow]
  field_simp

/-- **Item 7.** `Γ(2−s) = (1−s) Γ(1−s)`. -/
theorem gamma_pair_shift (s : ℂ) (h : 1 - s ≠ 0 ∧ ∀ m : ℕ, 1 - s ≠ -m) :
    Complex.Gamma (2 - s) = (1 - s) * Complex.Gamma (1 - s) := by
  have := Complex.Gamma_add_one (1 - s) h.1
  have h2 : (1 : ℂ) - s + 1 = 2 - s := by ring
  rwa [h2] at this

/-- **Item 8.** The first nonzero dual index is at or beyond the window. -/
theorem window_le_N₀ (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) : L.N ≤ N₀ := by
  by_contra h
  exact hN₀ (L.dual_window N₀ (not_le.mp h))

/-- The normalized tail `R(w) = Σ_{n > N₀} (D n / D N₀) (n/N₀)^{−w}`. -/
def R (L : StripLevel T) (N₀ : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0

lemma D_zero (L : StripLevel T) : L.D 0 = 0 := Theta.ThetaAux.a_zero L.dual_bound

lemma summable_dual_LSeries (L : StripLevel T) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeriesSummable L.D w := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) hw ⟨6, fun n hn => ?_⟩
  have h := L.dual_bound n
  have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
  rw [this]; exact h

/-- **Item 5.** The dual's Dirichlet series factors through its first nonzero term. -/
theorem LSeries_dual_factor (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeries L.D w = L.D N₀ * (N₀ : ℂ) ^ (-w) * (1 + R L N₀ w) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
  have hKne : L.D N₀ * (N₀ : ℂ) ^ (-w) ≠ 0 :=
    mul_ne_zero hN₀ ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.mpr hw0)).mpr hNc)
  set K := L.D N₀ * (N₀ : ℂ) ^ (-w) with hK
  -- the terms
  have hterm : ∀ n : ℕ, LSeries.term L.D w n =
      K * ((if n = N₀ then (1 : ℂ) else 0) +
        (if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0)) := by
    intro n
    rcases lt_trichotomy n N₀ with h | h | h
    · have : n ≠ N₀ := h.ne
      have h2 : ¬ N₀ < n := not_lt.mpr h.le
      simp [LSeries.term, this, h2, hbelow n h]
    · subst h
      simp [LSeries.term_of_ne_zero hN0, Complex.cpow_neg, hK]
      field_simp
    · have hn0 : n ≠ 0 := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have h1 : n ≠ N₀ := h.ne'
      rw [LSeries.term_of_ne_zero hn0]
      simp only [h1, ite_false, zero_add, h, ite_true]
      have hdiv : ((n : ℂ) / N₀) ^ (-w) = (n : ℂ) ^ (-w) / (N₀ : ℂ) ^ (-w) := by
        have := Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg N₀) (-w)
        simpa using this
      rw [hdiv, hK]
      have hq : (N₀ : ℂ) ^ (-w) ≠ 0 :=
        (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.mpr hw0)).mpr hNc
      field_simp
      simp [Complex.cpow_neg, div_eq_mul_inv]
  have hsumT : Summable (LSeries.term L.D w) := summable_dual_LSeries L hw
  have hδ : Summable (fun n : ℕ => if n = N₀ then (1 : ℂ) else 0) :=
    (hasSum_ite_eq N₀ (1 : ℂ)).summable
  have hsum2 : Summable (fun n : ℕ => (if n = N₀ then (1 : ℂ) else 0) +
        (if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0)) := by
    have := hsumT.mul_left K⁻¹
    refine this.congr (fun n => ?_)
    rw [hterm n]; field_simp
  have hr : Summable (fun n : ℕ =>
        (if N₀ < n then (L.D n / L.D N₀) * ((n : ℂ) / N₀) ^ (-w) else 0)) := by
    have := hsum2.sub hδ
    refine this.congr (fun n => ?_)
    simp
  unfold LSeries R
  simp_rw [hterm]
  rw [tsum_mul_left, hδ.tsum_add hr, tsum_ite_eq]

/-- The conductor algebra: `(√q/2π)^{2−2s} · N₀^{s−2} = N₀⁻¹ · ((q/N₀)/(4π²))^{1−s}` for positive reals. -/
lemma conductor_algebra {q : ℝ} (hq : 0 < q) {N₀ : ℕ} (hN : N₀ ≠ 0) (s : ℂ) :
    (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ^ (2 - 2 * s) * (N₀ : ℂ) ^ (-(2 - s)) =
      (N₀ : ℂ)⁻¹ * ((((q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)) ^ (1 - s) := by
  have hNr : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hpi : 0 < 2 * π := by positivity
  have hA : 0 < Real.sqrt q / (2 * π) := div_pos hsq hpi
  have hB : 0 < (q / N₀) / (4 * π ^ 2) := by positivity
  have hAc : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hA.ne'
  have hBc : ((((q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hB.ne'
  rw [Complex.cpow_def_of_ne_zero hAc, Complex.cpow_def_of_ne_zero hBc,
    Complex.cpow_def_of_ne_zero hNc, ← Complex.ofReal_log hA.le, ← Complex.ofReal_log hB.le]
  have hinv : (N₀ : ℂ)⁻¹ = Complex.exp (-(Complex.log (N₀ : ℂ))) := by
    rw [Complex.exp_neg, Complex.exp_log hNc]
  have hlN : Complex.log (N₀ : ℂ) = ((Real.log N₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hNr.le]
  rw [hinv, ← Complex.exp_add, ← Complex.exp_add, hlN]
  congr 1
  have e1 : Real.log (Real.sqrt q / (2 * π)) = Real.log q / 2 - Real.log (2 * π) := by
    rw [Real.log_div hsq.ne' hpi.ne', Real.log_sqrt hq.le]
  have e2 : Real.log ((q / N₀) / (4 * π ^ 2)) = Real.log q - Real.log N₀ - 2 * Real.log (2 * π) := by
    have : (4 : ℝ) * π ^ 2 = (2 * π) ^ 2 := by ring
    rw [Real.log_div (by positivity) (by positivity), Real.log_div hq.ne' hNr.ne', this,
      Real.log_pow]
    push_cast; ring
  rw [e1, e2]
  push_cast
  ring

/-- **Item 6.** The conductor form: the conductor is `q/N₀`, not `q`. -/
theorem F_eq_conductor_form (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) :
    L.F s = -(L.D N₀ / (L.c * N₀)) * (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) *
      (Complex.Gamma (2 - s) / Complex.Gamma s) * (1 + R L N₀ (2 - s)) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hc := L.c_ne
  have hw : 5 / 2 < (2 - s).re := by simp; linarith
  have hcast : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = ((((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)) := by
    push_cast; rfl
  have hcast2 : ((Real.sqrt L.q / (2 * π) : ℂ)) = (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [F_eq_dual_LSeries L hs hΓ, LSeries_dual_factor L N₀ hN₀ hbelow hw, hcast, hcast2]
  have key := conductor_algebra L.q_pos hN0 s
  calc _ = -L.c⁻¹ * ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - 2 * s) *
        (N₀ : ℂ) ^ (-(2 - s))) * L.D N₀ * Complex.Gamma (2 - s) / Complex.Gamma s *
        (1 + R L N₀ (2 - s)) := by ring
    _ = _ := by rw [key]; field_simp

end Bridge.CMStrip

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.CMStrip.theta_dual_fricke
#print axioms BrandtBridge.Bridge.CMStrip.completed_swap
#print axioms BrandtBridge.Bridge.CMStrip.completed_dual_eq_LSeries
#print axioms BrandtBridge.Bridge.CMStrip.F_eq_dual_LSeries
#print axioms BrandtBridge.Bridge.CMStrip.LSeries_dual_factor
#print axioms BrandtBridge.Bridge.CMStrip.F_eq_conductor_form
#print axioms BrandtBridge.Bridge.CMStrip.gamma_pair_shift
#print axioms BrandtBridge.Bridge.CMStrip.window_le_N₀
