import OAI.Bridge.HilbertPolya
import OAI.NumberTheory.DirichletL.Hecke.Euler

/-!
# The twisted CM tower, wired into OpenAI's L-functions (2026-10-20)

**The tower.** At each prime level `p_k ≡ 2 mod 3`, take the supersingular module. Let `P_η` be the
η-twisted CM vector of discriminant `D = −3c²`, and set
`S_k(n) = ⟨P_η, B(n)P_η⟩ = Σ_{x,y} η(x) η̄(y) #Hom_n(E_x, E_y)`.
In characteristic 0, `Hom(E_x, E_y)` is the binary CM lattice, so `S_k(n) = h·w·a_η(n)` for every
`n` below about `p_k/|D|` (Deuring lifting, Gross–Zagier). Here `a_η(n) = Σ_{N I = n} η(I)` is OpenAI's
coefficient (`lCoeff`).

Numerically (`TWISTED_CM_RESULTS.md`), for the cubic ring class characters of conductor 6 and 9, the
first prime `ℓ` with `S(ℓ) ≠ 6a_η(ℓ)` is the first prime at or just past `p/|D|`, at every
`p ≤ 50021`. That is the `window` field below.

**Complex time.** `n^{−s} = e^{−s log n}`, so the Dirichlet series `Σ S_k(n) n^{−s}` is the tower's
evolution at complex time `s`.

Proved (standard axioms):
* `coeff_tendsto`: `S_k(n) → c·a_η(n)` for every `n`.
* `LSeries_tendsto`: the complex-time evolution converges on `Re s > κ + 1`, by dominated convergence.
* `complexTime_tendsto`: `c⁻¹ Σ S_k(n) n^{−s} → L(η, s)`, OpenAI's `LFunction`, for `Re s > max(κ + 1, 1)`.
* `inverse_tendsto`: its inverse converges to OpenAI's `reciprocal η s = 1/L(η, s)`. So the tower gives
  `1/L` as well, at complex time.
* `towerSignal_tendsto`: the tower's signal converges to OpenAI's `signal` at each `x > 0`. OpenAI's
  contour moves from `Re w = 2` to `Re w = σ₀ ≥ 2` for all `x > 0` (`signal_eq_line`), the tower's
  series is uniformly close to `L(η, ·)` on `Re w = σ₀` (`tailErr_tendsto`, `line_close`), so its
  inverse is uniformly bounded (`inverse_bound`), and dominated convergence in `Im w` applies.
* `riemannHypothesis_of_window_bounds`: if each tower signal is square-root bounded on its window,
  OpenAI's chain gives Mathlib's `RiemannHypothesis`.

Open:
* The window bound is the RH input. Given `towerSignal_tendsto` it is equivalent to OpenAI's signal
  bound at `½`, so this is a reformulation, not a reduction. It states RH as a finite-level statement
  at each `p_k`, holding on a window that grows linearly in `p_k`.
* At a fixed level the bound cannot hold for all `x`: past `p_k/|D|` the coefficients are weight-2
  sized (about `√n`).
-/

namespace OAI

noncomputable section
open Filter Asymptotics Topology
open scoped Classical

namespace Bridge.CMTower
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal SevenEighths.HeckeZeroSupremum
open Bridge.ForceHalf Bridge.HalfFill

/-- OpenAI's L-coefficients, `a_η(n) = Σ_{N I = n} η(I)`. -/
def lCoeff (η : Character) : ℕ → ℂ := ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)

/-- **The twisted CM tower of `η`.** `S k n = ⟨P_η, B(n)P_η⟩` at the `k`-th level. Its coefficients are
eventually exact (`window`, Deuring lifting) and polynomially bounded (`bound`). -/
structure Tower (η : Character) where
  S : ℕ → ℕ → ℂ
  c : ℂ
  c_ne : c ≠ 0
  window : ∀ n, ∀ᶠ k in atTop, S k n = c * lCoeff η n
  C : ℝ
  κ : ℝ
  bound : ∀ k n, ‖S k n‖ ≤ C * (n : ℝ) ^ κ

variable {η : Character}

theorem Tower.C_nonneg (T : Tower η) : 0 ≤ T.C := by
  have h := T.bound 0 1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (norm_nonneg _).trans h

/-- **Coefficients converge.** -/
theorem coeff_tendsto (T : Tower η) (n : ℕ) :
    Tendsto (fun k => T.S k n) atTop (𝓝 (T.c * lCoeff η n)) :=
  tendsto_const_nhds.congr' (by filter_upwards [T.window n] with k hk using hk.symm)

/-- **The complex-time evolution converges** on `Re s > κ + 1`. -/
theorem LSeries_tendsto (T : Tower η) {s : ℂ} (hs : T.κ + 1 < s.re) :
    Tendsto (fun k => LSeries (T.S k) s) atTop (𝓝 (LSeries (T.c • lCoeff η) s)) := by
  unfold LSeries
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => T.C * (n : ℝ) ^ (T.κ - s.re)) ?_ ?_ ?_
  · exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  · intro n
    simp only [LSeries.term_def, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact tendsto_const_nhds
    · exact (coeff_tendsto T n).div_const _
  · refine Eventually.of_forall (fun k n => ?_)
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn
      rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith)), mul_zero]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.rpow_sub hpos, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (T.bound k n) (Real.rpow_nonneg hpos.le _)

/-- **The complex-time evolution converges to OpenAI's `L(η, s)`** on `Re s > max(κ + 1, 1)`. -/
theorem complexTime_tendsto (T : Tower η) {s : ℂ} (hκ : T.κ + 1 < s.re) (h1 : 1 < s.re) :
    Tendsto (fun k => T.c⁻¹ * LSeries (T.S k) s) atTop (𝓝 (LFunction η s)) := by
  have h := (LSeries_tendsto T hκ).const_mul T.c⁻¹
  rwa [LSeries_smul, ← mul_assoc, inv_mul_cancel₀ T.c_ne, one_mul, lCoeff,
    ← LFunction_eq_normFiber_LSeries η h1] at h

/-- **The inverse converges to OpenAI's `1/L(η, s)`** (`HeckeReciprocal.reciprocal`). -/
theorem inverse_tendsto (T : Tower η) {s : ℂ} (hκ : T.κ + 1 < s.re) (h1 : 1 < s.re) :
    Tendsto (fun k => (T.c⁻¹ * LSeries (T.S k) s)⁻¹) atTop
      (𝓝 (HeckeReciprocal.reciprocal η s)) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  have hs1 : s ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  rw [HeckeReciprocal.reciprocal_eq_inv η hs0 hs1]
  exact (complexTime_tendsto T hκ h1).inv₀ (LFunction_ne_zero_of_one_lt_re η h1)

/-! ## The tower's signal and OpenAI's -/

/-- The tower's amplitude: OpenAI's Gaussian times the tower's complex-time inverse. -/
def towerAmplitude (T : Tower η) (k : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((s - 5 / 6) ^ 2) * (T.c⁻¹ * LSeries (T.S k) s)⁻¹

/-- The tower's signal, on the line `Re w = σ₀`. It is OpenAI's `signal` with `1/L` replaced by the
tower's inverse. -/
def towerSignal (T : Tower η) (k : ℕ) (σ₀ c x : ℝ) : ℂ :=
  (x : ℂ) ^ (c : ℂ) * mellinInv (-σ₀) (fun s => towerAmplitude T k (-s)) x

/-! ### Helpers for `towerSignal_tendsto` -/

section Helpers

open MeasureTheory SevenEighths.Continuation

/-- OpenAI's coefficients inherit the tower's polynomial bound (through the `window`). -/
theorem lCoeff_norm_le (T : Tower η) (n : ℕ) :
    ‖lCoeff η n‖ ≤ (‖T.c‖⁻¹ * T.C) * (n : ℝ) ^ T.κ := by
  have h : ‖T.c * lCoeff η n‖ ≤ T.C * (n : ℝ) ^ T.κ := by
    obtain ⟨k, hk⟩ := (T.window n).exists
    rw [← hk]
    exact T.bound k n
  have hc : 0 < ‖T.c‖ := norm_pos_iff.mpr T.c_ne
  rw [norm_mul] at h
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- The tower's normalized coefficients are polynomially bounded. -/
theorem normalized_norm_le (T : Tower η) (k n : ℕ) :
    ‖(T.c⁻¹ • T.S k) n‖ ≤ (‖T.c‖⁻¹ * T.C) * (n : ℝ) ^ T.κ := by
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.bound k n) (by positivity)

/-- The difference between the normalized tower coefficients and OpenAI's. -/
def tdiff (T : Tower η) (k : ℕ) : ℕ → ℂ := T.c⁻¹ • T.S k - lCoeff η

theorem tdiff_norm_le (T : Tower η) (k n : ℕ) :
    ‖tdiff T k n‖ ≤ 2 * ((‖T.c‖⁻¹ * T.C) * (n : ℝ) ^ T.κ) := by
  unfold tdiff
  rw [Pi.sub_apply]
  linarith [norm_sub_le ((T.c⁻¹ • T.S k) n) (lCoeff η n), normalized_norm_le T k n,
    lCoeff_norm_le T n]

theorem summable_of_bound {f : ℕ → ℂ} {A κ : ℝ} {w : ℂ} (hw : κ + 1 < w.re)
    (h : ∀ n : ℕ, ‖f n‖ ≤ A * (n : ℝ) ^ κ) : LSeriesSummable f w :=
  LSeriesSummable_of_le_const_mul_rpow (x := κ + 1) hw ⟨A, fun n _ => by simpa using h n⟩

/-- The `ℓ¹` size of the coefficient error on the line `Re w = σ₀`. -/
def tailErr (T : Tower η) (σ₀ : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term (tdiff T k) (σ₀ : ℂ) n‖

theorem tailErr_tendsto (T : Tower η) {σ₀ : ℝ} (hσ : T.κ + 1 < σ₀) :
    Tendsto (tailErr T σ₀) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (𝓕 := (atTop : Filter ℕ)) (f := fun k n => ‖LSeries.term (tdiff T k) (σ₀ : ℂ) n‖)
    (g := fun _ => (0 : ℝ))
    (bound := fun n : ℕ => 2 * (‖T.c‖⁻¹ * T.C) * (n : ℝ) ^ (T.κ - σ₀)) ?_ ?_ ?_
  · have h' : Tendsto (fun k => ∑' n : ℕ, ‖LSeries.term (tdiff T k) (σ₀ : ℂ) n‖) atTop (𝓝 0) := by
      simpa using h
    exact h'
  · exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  · intro n
    simp only [LSeries.norm_term_eq]
    split_ifs with hn
    · exact tendsto_const_nhds
    · have h := (((coeff_tendsto T n).const_mul T.c⁻¹).sub_const (lCoeff η n)).norm.div_const
        ((n : ℝ) ^ ((σ₀ : ℂ).re))
      rw [← mul_assoc, inv_mul_cancel₀ T.c_ne, one_mul, sub_self, norm_zero, zero_div] at h
      refine h.congr (fun k => ?_)
      simp [tdiff]
  · refine Eventually.of_forall (fun k n => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn
      rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith)), mul_zero]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.rpow_sub hpos, ← mul_div_assoc]
      simp only [Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (by simpa [mul_assoc] using tdiff_norm_le T k n)
        (Real.rpow_nonneg hpos.le _)

/-- On the line `Re w = σ₀`, the tower's normalized series is within `tailErr` of `L(η, w)`. -/
theorem line_close (T : Tower η) {σ₀ : ℝ} (hσ : T.κ + 1 < σ₀) (h1 : 1 < σ₀) (k : ℕ) {w : ℂ}
    (hw : w.re = σ₀) :
    ‖T.c⁻¹ * LSeries (T.S k) w - LFunction η w‖ ≤ tailErr T σ₀ k := by
  have hw1 : 1 < w.re := hw ▸ h1
  have hf : LSeriesSummable (T.c⁻¹ • T.S k) w :=
    summable_of_bound (by rw [hw]; exact hσ) (normalized_norm_le T k)
  have hg : LSeriesSummable (lCoeff η) w :=
    summable_of_bound (by rw [hw]; exact hσ) (lCoeff_norm_le T)
  have hL : LFunction η w = LSeries (lCoeff η) w := by
    rw [lCoeff]; exact LFunction_eq_normFiber_LSeries η hw1
  have hd : T.c⁻¹ * LSeries (T.S k) w - LFunction η w = LSeries (tdiff T k) w := by
    rw [tdiff, LSeries_sub hf hg, LSeries_smul, hL]
  rw [hd]
  have hs : LSeriesSummable (tdiff T k) w := hf.sub hg
  have hs' := hs.norm
  unfold LSeries tailErr
  refine (norm_tsum_le_tsum_norm hs').trans (le_of_eq (tsum_congr (fun n => ?_)))
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hw, Complex.ofReal_re]

/-- **Uniform bound on the tower's inverse** on the line `Re w = σ₀`, for large `k`. -/
theorem inverse_bound (T : Tower η) {σ₀ : ℝ} (hσ : T.κ + 1 < σ₀) (h2 : 2 ≤ σ₀) :
    ∃ M : ℝ, ∀ᶠ k in atTop, ∀ w : ℂ, w.re = σ₀ → ‖(T.c⁻¹ * LSeries (T.S k) w)⁻¹‖ ≤ M := by
  set B := HeckeReciprocalBound.bound 2 with hB
  have hL : ∀ w : ℂ, 2 ≤ w.re → 1 ≤ ‖LFunction η w‖ * B := by
    intro w hw
    have h1 : 1 < w.re := by linarith
    have hw0 : w ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
    have hw1 : w ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    have hr := HeckeReciprocalBound.reciprocal_norm_le η (σ := 2) (by norm_num) hw
    rw [HeckeReciprocal.reciprocal_eq_inv η hw0 hw1, norm_inv] at hr
    have hne : 0 < ‖LFunction η w‖ := norm_pos_iff.mpr (LFunction_ne_zero_of_one_lt_re η h1)
    calc (1 : ℝ) = ‖LFunction η w‖ * ‖LFunction η w‖⁻¹ := (mul_inv_cancel₀ hne.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hne.le
  have hBpos : 0 < B := by
    have h := hL 2 (by simp)
    by_contra hneg
    nlinarith [norm_nonneg (LFunction η 2), not_lt.mp hneg]
  refine ⟨2 * B, ?_⟩
  have hev : ∀ᶠ k in atTop, tailErr T σ₀ k < 1 / (2 * B) :=
    (tailErr_tendsto T hσ).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with k hk w hw
  have hcl := line_close T hσ (by linarith) k hw
  have hLw := hL w (by rw [hw]; exact h2)
  have hLw' : 1 / B ≤ ‖LFunction η w‖ := by
    rw [div_le_iff₀ hBpos]; linarith
  have hsub := norm_sub_norm_le (LFunction η w) (T.c⁻¹ * LSeries (T.S k) w)
  rw [norm_sub_rev] at hsub
  have hhalf : 1 / (2 * B) = 1 / B - 1 / (2 * B) := by field_simp; ring
  have hxlow : 1 / (2 * B) < ‖T.c⁻¹ * LSeries (T.S k) w‖ := by linarith
  rw [norm_inv]
  calc ‖T.c⁻¹ * LSeries (T.S k) w‖⁻¹ ≤ (1 / (2 * B))⁻¹ := inv_anti₀ (by positivity) hxlow.le
    _ = 2 * B := by field_simp

/-- A vertical-line representation of `x^c · mellinInv (-σ) (Gaussian · G)`. -/
theorem line_rep (G : ℂ → ℂ) (c σ x : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ (c : ℂ) * mellinInv (-σ) (fun s => Complex.exp ((-s - 5 / 6) ^ 2) * G (-s)) x =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ y : ℝ, gaussianContourIntegrand G c x ((σ : ℂ) + y * Complex.I) := by
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold gaussianContourIntegrand
  have he : -(((-σ : ℝ) : ℂ) + (-y : ℝ) * Complex.I) = (σ : ℂ) + y * Complex.I := by
    push_cast; ring
  rw [he, ← mul_assoc, ← Complex.cpow_add]
  · ring_nf
  · exact Complex.ofReal_ne_zero.mpr hx.ne'

/-- OpenAI's signal on the line `Re w = B`, for every `x > 0` (`contour_shift` is only for `x ≤ 1`). -/
theorem signal_eq_line (c B : ℝ) (hB : 2 ≤ B) {x : ℝ} (hx : 0 < x) :
    signal η (fun _ => (1 : ℂ)) c x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, gaussianContourIntegrand (quotient η (fun _ => (1 : ℂ))) c x
        ((B : ℂ) + y * Complex.I) := by
  have hH : ∀ s : ℂ, 41999 / 48000 < s.re → ‖(fun _ : ℂ => (1 : ℂ)) s - 1‖ ≤ 1 / 2 := by
    intro s _; simp
  have hD : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) {s : ℂ | 41999 / 48000 < s.re} :=
    differentiableOn_const _
  rw [signal_eq_contour η _ c hx]
  congr 1
  apply vertical_integral_eq_of_gaussian_bound
    (C := max (x ^ (2 + c)) (x ^ (B + c)) * Real.exp ((B - 5 / 6) ^ 2) * quotientBound) _ hB
  · apply gaussianContourIntegrand_differentiableOn _ c hx
    intro z hz
    exact (quotient_differentiableAt η _ hD (by linarith [hz.1])).differentiableWithinAt
  · intro a ha y
    rw [norm_gaussianContourIntegrand _ _ _ _ hx]
    have hxpow : x ^ (a + c) ≤ max (x ^ (2 + c)) (x ^ (B + c)) := by
      rcases le_total x 1 with h | h
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith [ha.1]))
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le h (by linarith [ha.2]))
    have hexp : Real.exp ((a - 5 / 6) ^ 2) ≤ Real.exp ((B - 5 / 6) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [ha.1, ha.2]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul _ (quotient_bound η _ hH (by simpa using ha.1)) (norm_nonneg _)
      (mul_nonneg (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)) (Real.exp_pos _).le)
    exact mul_le_mul hxpow hexp (Real.exp_pos _).le
      (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _))

end Helpers

open MeasureTheory SevenEighths.Continuation in
/-- **The tower's signal converges to OpenAI's.** Shift OpenAI's contour from `Re w = 2` to
`σ₀ ≥ 2` (`signal_eq_line`, via `vertical_integral_eq_of_gaussian_bound`, as in OpenAI's `contour_shift`
but for all `x > 0`); the integrand is analytic on `Re w > 1` with Gaussian decay, and `quotient_bound`
bounds `1/L` there. On `Re w = σ₀` the tower's series converges uniformly in `Im w` (`line_close`,
`tailErr_tendsto`, with `|n^{−w}| = n^{−σ₀}`), and `|L(η, w)|` is bounded below there
(`inverse_bound`), so dominated convergence applies. -/
theorem towerSignal_tendsto (T : Tower η) {σ₀ : ℝ} (hσ : T.κ + 1 < σ₀) (h2 : 2 ≤ σ₀) (c : ℝ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => towerSignal T k σ₀ c x) atTop (𝓝 (signal η (fun _ => (1 : ℂ)) c x)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [signal_eq_line c σ₀ h2 hx]
  have key : ∀ k, towerSignal T k σ₀ c x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, gaussianContourIntegrand (fun s => (T.c⁻¹ * LSeries (T.S k) s)⁻¹) c x
        ((σ₀ : ℂ) + y * Complex.I) :=
    fun k => line_rep (fun s => (T.c⁻¹ * LSeries (T.S k) s)⁻¹) c σ₀ x hx
  obtain ⟨M, hM⟩ := inverse_bound T hσ h2
  have hlim : Tendsto (fun k => ∫ y : ℝ, gaussianContourIntegrand
      (fun s => (T.c⁻¹ * LSeries (T.S k) s)⁻¹) c x ((σ₀ : ℂ) + y * Complex.I)) atTop
      (𝓝 (∫ y : ℝ, gaussianContourIntegrand (quotient η (fun _ => (1 : ℂ))) c x
        ((σ₀ : ℂ) + y * Complex.I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ => (x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) * M) * Real.exp (-(y ^ 2)))
      ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun k => ?_)
      have hab : LSeries.abscissaOfAbsConv (T.S k) ≤ ((T.κ + 1 : ℝ) : EReal) :=
        LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨T.C, fun n _ => T.bound k n⟩
      have hcont : Continuous (fun y : ℝ => LSeries (T.S k) ((σ₀ : ℂ) + y * Complex.I)) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hlt : LSeries.abscissaOfAbsConv (T.S k) < (((σ₀ : ℂ) + y * Complex.I).re : EReal) := by
          refine lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr ?_)
          simpa using hσ
        have hd : DifferentiableAt ℂ (LSeries (T.S k)) ((σ₀ : ℂ) + y * Complex.I) :=
          (LSeries_hasDerivAt hlt).differentiableAt
        exact hd.continuousAt.comp (f := fun v : ℝ => (σ₀ : ℂ) + v * Complex.I)
          (by fun_prop : Continuous (fun v : ℝ => (σ₀ : ℂ) + v * Complex.I)).continuousAt
      have hm : Measurable (fun y : ℝ => (T.c⁻¹ * LSeries (T.S k) ((σ₀ : ℂ) + y * Complex.I))⁻¹) :=
        (continuous_const.mul hcont).measurable.inv
      have hA : Continuous (fun y : ℝ => (x : ℂ) ^ (((σ₀ : ℂ) + y * Complex.I) + (c : ℂ)) *
          Complex.exp ((((σ₀ : ℂ) + y * Complex.I) - 5 / 6) ^ 2)) := by
        refine Continuous.mul ?_ (by fun_prop)
        exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
      exact (hA.measurable.mul hm).aestronglyMeasurable
    · filter_upwards [hM] with k hk
      refine Eventually.of_forall (fun y => ?_)
      rw [norm_gaussianContourIntegrand _ _ _ _ hx]
      have hk' := hk ((σ₀ : ℂ) + y * Complex.I) (by simp)
      have e1 : 0 ≤ x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) :=
        mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' e1)
        (Real.exp_pos (-(y ^ 2))).le
    · have hg : Integrable (fun y : ℝ => (x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) * M) *
          Real.exp (-(y ^ 2))) := by
        simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num)).const_mul
          (x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) * M)
      exact hg
    · refine Eventually.of_forall (fun y => ?_)
      have h := (inverse_tendsto T (s := (σ₀ : ℂ) + y * Complex.I) (by simpa using hσ)
        (by simpa using (by linarith : 1 < σ₀))).const_mul
        ((x : ℂ) ^ (((σ₀ : ℂ) + y * Complex.I) + (c : ℂ)) *
          Complex.exp ((((σ₀ : ℂ) + y * Complex.I) - 5 / 6) ^ 2))
      simpa [gaussianContourIntegrand, quotient] using h
  exact (hlim.const_mul _).congr (fun k => (key k).symm)

/-! ## RH from the window bound -/

/-- `ζ ≠ 0` on `Re s > ½` gives Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_zeta_ne_zero (hzf : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hs htriv _
  have hpos : 0 < s.re := by
    by_contra hn
    exact htriv (HilbertPolya.trivial_of_zero_of_re_nonpos hs (not_lt.mp hn))
  have hlt : s.re < 1 := by
    by_contra hn
    exact hzf s (by linarith [not_lt.mp hn]) hs
  have hnear := Bridge.DeBruijnLadder.near_line_of_zero_free hzf ⟨hs, hpos, hlt⟩
  have := abs_le.mp hnear
  linarith [this.1, this.2]

/-- **RH from square-root bounds on the windows.** For each primitive `η`, there is a tower whose
signals are eventually (in `k`, at each fixed `x`) bounded by `B·x^{½+c+ω}`. Then OpenAI's signal is,
the probe pair at `½` is filled, and OpenAI's chain gives RH. -/
theorem riemannHypothesis_of_window_bounds (c σ₀ : ℝ) (h2 : 2 ≤ σ₀)
    (tower : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → Tower η)
    (hσ : ∀ η hp, (tower η hp).κ + 1 < σ₀)
    (hwin : ∀ η hp, ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x →
      ∀ᶠ k in atTop, ‖towerSignal (tower η hp) k σ₀ c x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω)) :
    RiemannHypothesis := by
  have hsig : ∀ ω : ℝ, 0 < ω → ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
      signal η (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)) := by
    intro ω hω η hp
    obtain ⟨B, X, hX, hb⟩ := hwin η hp ω hω
    apply IsBigO.of_bound B
    filter_upwards [eventually_ge_atTop X] with x hx
    have hx0 : 0 < x := hX.trans_le hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact le_of_tendsto (towerSignal_tendsto (tower η hp) (hσ η hp) h2 c hx0).norm (hb x hx)
  apply riemannHypothesis_of_zeta_ne_zero
  exact rh_of_probePair_half (c := c) (fun hb => ⟨(beta - 1 / 2) / 2, 1, by linarith, by linarith,
    one_pos, probePair_of_signal_small (fun η hp => hsig _ (by linarith) η hp)⟩)

end Bridge.CMTower

end

end OAI

#print axioms OAI.Bridge.CMTower.LSeries_tendsto
#print axioms OAI.Bridge.CMTower.complexTime_tendsto
#print axioms OAI.Bridge.CMTower.inverse_tendsto
#print axioms OAI.Bridge.CMTower.towerSignal_tendsto
#print axioms OAI.Bridge.CMTower.riemannHypothesis_of_zeta_ne_zero
#print axioms OAI.Bridge.CMTower.riemannHypothesis_of_window_bounds
