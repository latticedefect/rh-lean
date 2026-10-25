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
