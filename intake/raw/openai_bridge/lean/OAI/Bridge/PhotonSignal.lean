import OAI.Bridge.PhotonRenorm
import OAI.Bridge.CMShift
import OAI.Bridge.ForceHalf

/-!
# Complex time on the photon tower: OpenAI's η₀ signal from the renormalized levels (2026-10-20)

`PhotonRenorm` builds the photon target `L_* = L(η₀)·E`, where `E` is the Ramanujan factor at 2 and 3. `CMShift`
puts OpenAI's Gaussian at `5/6 + iT` (complex time). This file joins them.

* `LFunction_ne_zero_of_signal_small` (**proved**): OpenAI's probe step `ForceHalf.nonzero_of_probe_bounds_at`
  at `θ = ½`, applied to **one** character with `H = 1` and `J = signal`. If `signal χ 1 c = O(x^{½+c+ω})` for
  every `ω > 0`, then `L(χ, s) ≠ 0` on `Re s > ½`. The family supremum `β*` is not needed.
* `riemannHypothesis_of_eta0_signal` (**proved**): the case `χ = η₀`, where `L(η₀) = ζ·L(χ₋₃)`. This gives Mathlib's
  `RiemannHypothesis` from OpenAI's η₀ signal alone.
* `RenormalizedTower.tendsto_Lstar` (**proved**): `PhotonRenorm`'s renormalized tower converges to `L_*`
  pointwise, off `s = 1`.
* `PhotonSignalTower`: renormalized photon levels `R_k` on the line `Re s = 3`, converging to `L_*` and bounded
  below. Their complex-time inverse is `G_k = E/R_k`, and `G_k → E/L_* = 1/L(η₀)` (`inverse_tendsto`).
* `photonSignalShift_tendsto` (**proved**): the levels' shifted signals converge to OpenAI's shifted η₀ signal
  at every complex time `T` (dominated convergence on the line).
* `riemannHypothesis_of_photon_signal` (**proved**): shifted window bounds at `½` for the renormalized photon
  levels give RH.

Numerics (`PHOTON_RESULTS.md`): through complex time the photon levels see `ζ_K`'s zeros at exponent `½`
(0.48–0.51 at p = 5003 … 100019), and the bound at `½` near them is nearly flat. The raw levels miss the
window bound between zeros: their own weight-2 line `Re s = 1`, together with the photon zero at
`s ≈ 2 − 1.5/(X² L_*(2))`, is the dual that the renormalization removes. The window bound for `R_k` itself
(`hwin`) is the RH-strength input.
-/

namespace OAI

noncomputable section
open Filter Topology Complex MeasureTheory Asymptotics
open scoped Real

namespace Bridge.PhotonSignal
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal SevenEighths.Continuation
open Bridge.CMShift Bridge.PhotonRenorm Bridge.Hurwitz Bridge.PhotonSector

/-! ## OpenAI's probe step for one character -/

/-- **One character's signal at `½` clears its L-function.** OpenAI's `nonzero_of_probe_bounds_at` at
`θ = ½`, with `H = 1`, `J = signal χ 1 c`, `β = 1` and `σ = ½ − ω`, so that the margin is `½ − ω`. -/
theorem LFunction_ne_zero_of_signal_small (χ : Character) (c : ℝ)
    (h : ∀ ω : ℝ, 0 < ω → signal χ (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hpole : ρ ≠ 1 ∨ χ.residue ≠ 1) : LFunction χ ρ ≠ 0 := by
  set ω : ℝ := min ((ρ.re - 1 / 2) / 2) (1 / 4) with hω
  have hω0 : 0 < ω := lt_min (by linarith) (by norm_num)
  have hω1 : ω ≤ (ρ.re - 1 / 2) / 2 := min_le_left _ _
  have hω2 : ω ≤ 1 / 4 := min_le_right _ _
  have hmargin : Bridge.Socket.margin (1 / 2) 1 ω (1 / 2 - ω) = 1 / 2 - ω := by
    unfold Bridge.Socket.margin; rw [min_eq_left (by linarith)]; ring
  refine ForceHalf.nonzero_of_probe_bounds_at (1 / 2) le_rfl (by norm_num) χ (fun _ => (1 : ℂ))
    (signal χ (fun _ => (1 : ℂ)) c) 1 ω (1 / 2 - ω) c hω0 analyticOnNhd_const
    (fun s _ => by simp) (by simpa only [add_comm, add_left_comm, add_assoc] using h ω hω0) ?_ ?_ hpole ?_
  · simp only [sub_self]; exact isBigO_zero _ _
  · rw [hmargin]; linarith
  · rw [hmargin]; linarith

/-- **RH from OpenAI's η₀ signal alone.** `L(η₀, s) = ζ(s) L(s, χ₋₃)`. -/
theorem riemannHypothesis_of_eta0_signal (c : ℝ)
    (h : ∀ ω : ℝ, 0 < ω → signal η₀ (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω))) :
    RiemannHypothesis := by
  apply CMTower.riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases h1 : s = 1
  · simpa [h1] using riemannZeta_one_ne_zero
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have hH := LFunction_ne_zero_of_signal_small η₀ c h hs (Or.inl h1)
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0 h1] at hH
  have h' := (mul_ne_zero_iff.mp hH).1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h'

/-! ## The renormalized photon levels on the line `Re s = 3` -/

/-- A crude bound for a Hecke polynomial on `Re s ≥ 0`. -/
theorem norm_heckePoly_le (a : ℝ) {p : ℕ} (hp : 0 < p) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖heckePoly a p s‖ ≤ 1 + |a| + p := by
  have hT : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)
  have hT0 := norm_nonneg ((p : ℂ) ^ (-s))
  unfold heckePoly
  calc ‖1 - (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2‖
      ≤ ‖1 - (a : ℂ) * (p : ℂ) ^ (-s)‖ + ‖(p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖(a : ℂ) * (p : ℂ) ^ (-s)‖) + ‖(p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 1 + |a| * 1 + p * 1 ^ 2 := by
        rw [norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        gcongr
    _ = 1 + |a| + p := by ring

theorem norm_E_le {s : ℂ} (hs : 0 ≤ s.re) : ‖E s‖ ≤ 15 := by
  unfold E
  rw [norm_mul]
  have h2 := norm_heckePoly_le 0 (p := 2) (by norm_num) hs
  have h3 := norm_heckePoly_le 1 (p := 3) (by norm_num) hs
  norm_num at h2 h3
  calc ‖heckePoly 0 2 s‖ * ‖heckePoly 1 3 s‖ ≤ 3 * 5 :=
        mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
    _ = 15 := by norm_num

/-- **`PhotonRenorm`'s tower converges to `L_*` pointwise** off `s = 1`. This is the `line_tendsto` field below. -/
theorem RenormalizedTower.tendsto_Lstar (T : RenormalizedTower) {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun k => T.R k s) atTop (𝓝 (Lstar s)) := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h := (T.converges.tendsto_at (show s ∈ U from hs)).div_const (s - 1)
  rw [HeckeReciprocal.regularizedL_eq η₀ h0 h1] at h
  convert h using 1
  · funext k; rw [T.reg_eq k s hs h1]; field_simp
  · unfold Lstar; field_simp

/-- **Renormalized photon levels on the line `Re s = 3`.** They converge to the photon target `L_*`, are
bounded below by a level-independent `δ`, and come with windows `N_k → ∞`. -/
structure PhotonSignalTower where
  R : ℕ → ℂ → ℂ
  line_continuous : ∀ k, Continuous fun y : ℝ => R k ((3 : ℂ) + y * I)
  line_tendsto : ∀ s : ℂ, s.re = 3 → Tendsto (fun k => R k s) atTop (𝓝 (Lstar s))
  δ : ℝ
  δ_pos : 0 < δ
  line_lower : ∀ k, ∀ s : ℂ, s.re = 3 → δ ≤ ‖R k s‖
  N : ℕ → ℕ
  N_tendsto : Tendsto N atTop atTop

namespace PhotonSignalTower

variable (P : PhotonSignalTower)

/-- The level's complex-time inverse: `G_k = E / R_k`, which approximates `1/L(η₀) = E/L_*`. -/
def G (k : ℕ) (s : ℂ) : ℂ := E s / P.R k s

theorem inverse_tendsto {s : ℂ} (hs : s.re = 3) :
    Tendsto (fun k => P.G k s) atTop (𝓝 (HeckeReciprocal.reciprocal η₀ s)) := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hE : E s ≠ 0 := E_ne_zero (by rw [hs]; norm_num)
  have hL : LFunction η₀ s ≠ 0 := LFunction_ne_zero_of_one_lt_re η₀ (by rw [hs]; norm_num)
  have hLs : Lstar s ≠ 0 := mul_ne_zero hL hE
  rw [HeckeReciprocal.reciprocal_eq_inv η₀ h0 h1,
    show (LFunction η₀ s)⁻¹ = E s / Lstar s by unfold Lstar; field_simp]
  exact tendsto_const_nhds.div (P.line_tendsto s hs) hLs

theorem norm_G_le (k : ℕ) {s : ℂ} (hs : s.re = 3) : ‖P.G k s‖ ≤ 15 / P.δ := by
  unfold G
  rw [norm_div]
  exact div_le_div₀ (by norm_num) (norm_E_le (by rw [hs]; norm_num)) P.δ_pos (P.line_lower k s hs)

/-- The renormalized level's signal with OpenAI's Gaussian centred at `5/6 + iT`. -/
def photonSignalShift (k : ℕ) (c T x : ℝ) : ℂ :=
  (x : ℂ) ^ (c : ℂ) * mellinInv (-3) (fun s => Complex.exp ((-s - 5 / 6 - I * T) ^ 2) * P.G k (-s)) x

/-- **The renormalized levels' shifted signals converge to OpenAI's shifted η₀ signal**, at every complex
time `T` (dominated convergence on `Re w = 3`). -/
theorem photonSignalShift_tendsto (c T : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => P.photonSignalShift k c T x) atTop (𝓝 (shiftedSignal η₀ c T x)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [shiftedSignal_eq_line η₀ c T 3 (by norm_num) hx]
  have key : ∀ k, P.photonSignalShift k c T x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, shiftedIntegrand (P.G k) c T x (((3 : ℝ) : ℂ) + y * I) := fun k =>
    line_rep_shift (P.G k) c T 3 x hx
  refine (Tendsto.const_mul _ ?_).congr (fun k => (key k).symm)
  have hre : ∀ y : ℝ, (((3 : ℝ) : ℂ) + y * I).re = 3 := fun y => by simp
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ => (x ^ ((3 : ℝ) + c) * Real.exp (((3 : ℝ) - 5 / 6) ^ 2) * (15 / P.δ)) *
      Real.exp (-((y - T) ^ 2))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun k => ?_)
    have hR : Continuous fun y : ℝ => P.R k (((3 : ℝ) : ℂ) + y * I) := by
      simpa using P.line_continuous k
    have hEc : Continuous fun y : ℝ => E (((3 : ℝ) : ℂ) + y * I) :=
      E_differentiable.continuous.comp (by fun_prop)
    have hG : Continuous fun y : ℝ => P.G k (((3 : ℝ) : ℂ) + y * I) := by
      unfold G
      exact hEc.div hR fun y => norm_pos_iff.mp (P.δ_pos.trans_le (P.line_lower k _ (hre y)))
    have hA : Continuous (fun y : ℝ => (x : ℂ) ^ ((((3 : ℝ) : ℂ) + y * I) + (c : ℂ)) *
        Complex.exp (((((3 : ℝ) : ℂ) + y * I) - 5 / 6 - I * T) ^ 2)) := by
      refine Continuous.mul ?_ (by fun_prop)
      exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
    exact (hA.mul hG).aestronglyMeasurable
  · refine Eventually.of_forall (fun k => Eventually.of_forall (fun y => ?_))
    rw [norm_shiftedIntegrand _ _ _ _ _ hx]
    have e1 : 0 ≤ x ^ ((3 : ℝ) + c) * Real.exp (((3 : ℝ) - 5 / 6) ^ 2) :=
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.norm_G_le k (hre y)) e1)
      (Real.exp_pos _).le
  · have h0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
    exact (h0.comp_sub_right T).const_mul _
  · refine Eventually.of_forall (fun y => ?_)
    have h := (P.inverse_tendsto (hre y)).const_mul
      ((x : ℂ) ^ ((((3 : ℝ) : ℂ) + y * I) + (c : ℂ)) *
        Complex.exp (((((3 : ℝ) : ℂ) + y * I) - 5 / 6 - I * T) ^ 2))
    simpa [shiftedIntegrand] using h

/-- **The shifted window bound at `½`** for the renormalized level `k`. -/
def WindowBoundShift (k : ℕ) (c T ω B X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → x ≤ P.N k → ‖P.photonSignalShift k c T x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω)

/-- The window bounds pass to OpenAI's shifted η₀ signal. -/
theorem shiftedSignal_isBigO (c T : ℝ) {ω B X : ℝ} (hX : 0 < X) (h : ∀ k, P.WindowBoundShift k c T ω B X) :
    shiftedSignal η₀ c T =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)) := by
  apply IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop X] with x hx
  have hx0 : 0 < x := hX.trans_le hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  have hev : ∀ᶠ k in atTop, ‖P.photonSignalShift k c T x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp P.N_tendsto).eventually_ge_atTop x] with k hk
    exact h k x hx hk
  exact le_of_tendsto (P.photonSignalShift_tendsto c T hx0).norm hev

/-- **RH from the renormalized photon levels through complex time.** The `T = 0` window bounds are
OpenAI's η₀ signal at `½`; the `T ≠ 0` ones are where the bound is visible in computation. -/
theorem riemannHypothesis_of_photon_signal (c : ℝ)
    (hwin : ∀ T ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ ∀ k, P.WindowBoundShift k c T ω B X) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_eta0_signal c
  intro ω hω
  obtain ⟨B, X, hX, h⟩ := hwin 0 ω hω
  have := P.shiftedSignal_isBigO c 0 hX h
  rwa [shiftedSignal_zero] at this

end PhotonSignalTower

/-- **The target (open).** Renormalized photon levels whose shifted signals obey the window bound at `½`.
This is RH-strength: the constant tower `R_k = L_*` meets it exactly when OpenAI's η₀ signal is
`O(x^{½+c+ω})`. -/
theorem photonSignalTower_exists (c : ℝ) : ∃ P : PhotonSignalTower,
    ∀ T ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ ∀ k, P.WindowBoundShift k c T ω B X := by
  sorry

theorem riemannHypothesis_of_photon_complexTime : RiemannHypothesis := by
  obtain ⟨P, hP⟩ := photonSignalTower_exists 0
  exact P.riemannHypothesis_of_photon_signal 0 hP

end Bridge.PhotonSignal

end

end OAI

#print axioms OAI.Bridge.PhotonSignal.LFunction_ne_zero_of_signal_small
#print axioms OAI.Bridge.PhotonSignal.riemannHypothesis_of_eta0_signal
#print axioms OAI.Bridge.PhotonSignal.PhotonSignalTower.photonSignalShift_tendsto
#print axioms OAI.Bridge.PhotonSignal.PhotonSignalTower.riemannHypothesis_of_photon_signal
