import OAI.Bridge.PhotonSignal

/-!
# OpenAI's chain at `½`, connected to the towers (2026-10-20)

`ForceHalf` moves OpenAI's boundary to `θ = ½`, and `HalfFill` fills the mask and Euler clauses there
(`χ = η`, `H = 1`). What remains is OpenAI's signal at `½` for every primitive `η` of the Hecke family on
`ℤ[ω]`. This file connects each family member to a tower through one interface.

* `SignalTower η`: levels whose complex-time inverses `G_k` converge to OpenAI's `1/L(η, s)` on the line
  `Re s = 3`, with an eventual uniform bound there.
* `SignalTower.signalShift_tendsto` (**proved**): the levels' shifted signals converge to OpenAI's shifted
  signal at every complex time `t`.
* The two towers are instances:
  - `SignalTower.ofTower`: the CM cusp tower (`CMTower.Tower`, the twisted CM vectors of order ≥ 3, where
    the dual cancels on the window: `DualCancel`, `CMStrip`).
  - `SignalTower.ofPhoton`: the renormalized photon tower for `η₀` (`PhotonSignal`, target
    `L_* = L(η₀)·E`, Ward factor at 2 and 3).
* `uniformCommonProbe_half` (**proved**): window bounds at `½` for every family member give OpenAI's
  `UniformCommonProbeAt (1/2) c`.
* `hecke_family_ne_zero_of_towers` (**proved**): GRH for OpenAI's whole Hecke family on `Re s > ½`.
* `riemannHypothesis_of_towers` (**proved**): Mathlib's `RiemannHypothesis`.

The only inputs are the window bounds at `½` (`hwin`), one per character's tower. For `ζ` alone, the photon
route suffices (`PhotonSignal.riemannHypothesis_of_eta0_signal`).
-/

namespace OAI

noncomputable section
open Filter Topology Complex MeasureTheory Asymptotics
open scoped Real

namespace Bridge.HalfConnect
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal SevenEighths.HeckeZeroSupremum
open SevenEighths.Continuation
open Bridge.CMShift Bridge.ForceHalf Bridge.HalfFill Bridge.PhotonRenorm Bridge.PhotonSignal Bridge.Hurwitz

/-- **A signal tower for `η`:** complex-time inverses `G_k` on the line `Re s = 3`, converging to OpenAI's
`1/L(η, s)` with an eventual uniform bound. -/
structure SignalTower (η : Character) where
  G : ℕ → ℂ → ℂ
  line_measurable : ∀ k, Measurable fun y : ℝ => G k (((3 : ℝ) : ℂ) + y * I)
  M : ℝ
  line_bound : ∀ᶠ k in atTop, ∀ s : ℂ, s.re = 3 → ‖G k s‖ ≤ M
  line_tendsto : ∀ s : ℂ, s.re = 3 → Tendsto (fun k => G k s) atTop (𝓝 (HeckeReciprocal.reciprocal η s))

namespace SignalTower

variable {η : Character} (T : SignalTower η)

/-- The level's signal with OpenAI's Gaussian centred at `5/6 + it`. -/
def signalShift (k : ℕ) (c t x : ℝ) : ℂ :=
  (x : ℂ) ^ (c : ℂ) * mellinInv (-3) (fun s => Complex.exp ((-s - 5 / 6 - I * t) ^ 2) * T.G k (-s)) x

/-- **The levels' shifted signals converge to OpenAI's shifted signal**, at every complex time `t`. -/
theorem signalShift_tendsto (c t : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => T.signalShift k c t x) atTop (𝓝 (shiftedSignal η c t x)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [shiftedSignal_eq_line η c t 3 (by norm_num) hx]
  have key : ∀ k, T.signalShift k c t x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, shiftedIntegrand (T.G k) c t x (((3 : ℝ) : ℂ) + y * I) := fun k =>
    line_rep_shift (T.G k) c t 3 x hx
  refine (Tendsto.const_mul _ ?_).congr (fun k => (key k).symm)
  have hre : ∀ y : ℝ, (((3 : ℝ) : ℂ) + y * I).re = 3 := fun y => by simp
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ => (x ^ ((3 : ℝ) + c) * Real.exp (((3 : ℝ) - 5 / 6) ^ 2) * T.M) *
      Real.exp (-((y - t) ^ 2))) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun k => ?_)
    have hA : Continuous (fun y : ℝ => (x : ℂ) ^ ((((3 : ℝ) : ℂ) + y * I) + (c : ℂ)) *
        Complex.exp (((((3 : ℝ) : ℂ) + y * I) - 5 / 6 - I * t) ^ 2)) := by
      refine Continuous.mul ?_ (by fun_prop)
      exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
    exact (hA.measurable.mul (T.line_measurable k)).aestronglyMeasurable
  · filter_upwards [T.line_bound] with k hk
    refine Eventually.of_forall (fun y => ?_)
    rw [norm_shiftedIntegrand _ _ _ _ _ hx]
    have e1 : 0 ≤ x ^ ((3 : ℝ) + c) * Real.exp (((3 : ℝ) - 5 / 6) ^ 2) :=
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk _ (hre y)) e1)
      (Real.exp_pos _).le
  · have h0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
    exact (h0.comp_sub_right t).const_mul _
  · refine Eventually.of_forall (fun y => ?_)
    have h := (T.line_tendsto _ (hre y)).const_mul
      ((x : ℂ) ^ ((((3 : ℝ) : ℂ) + y * I) + (c : ℂ)) *
        Complex.exp (((((3 : ℝ) : ℂ) + y * I) - 5 / 6 - I * t) ^ 2))
    simpa [shiftedIntegrand] using h

/-- **The window bound at `½`:** at each `x ≥ X`, eventually in the level. -/
def WindowBound (c t ω B X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → ∀ᶠ k in atTop, ‖T.signalShift k c t x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω)

theorem shiftedSignal_isBigO {c t ω B X : ℝ} (hX : 0 < X) (h : T.WindowBound c t ω B X) :
    shiftedSignal η c t =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)) := by
  apply IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop X] with x hx
  have hx0 : 0 < x := hX.trans_le hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  exact le_of_tendsto (T.signalShift_tendsto c t hx0).norm (h x hx)

/-- At complex time `0` this is OpenAI's own signal. -/
theorem signal_isBigO {c ω B X : ℝ} (hX : 0 < X) (h : T.WindowBound c 0 ω B X) :
    signal η (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)) := by
  have := T.shiftedSignal_isBigO hX h
  rwa [shiftedSignal_zero] at this

end SignalTower

/-! ## The two towers -/

/-- **The CM cusp tower is a signal tower.** -/
def SignalTower.ofTower {η : Character} (T : CMTower.Tower η) (hσ : T.κ + 1 < 3) : SignalTower η where
  G k s := (T.c⁻¹ * LSeries (T.S k) s)⁻¹
  line_measurable k := by
    have hab : LSeries.abscissaOfAbsConv (T.S k) ≤ ((T.κ + 1 : ℝ) : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨T.C, fun n _ => T.bound k n⟩
    have hcont : Continuous (fun y : ℝ => LSeries (T.S k) (((3 : ℝ) : ℂ) + y * I)) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hlt : LSeries.abscissaOfAbsConv (T.S k) < ((((3 : ℝ) : ℂ) + y * I).re : EReal) := by
        refine lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr ?_)
        simpa using hσ
      have hd : DifferentiableAt ℂ (LSeries (T.S k)) (((3 : ℝ) : ℂ) + y * I) :=
        (LSeries_hasDerivAt hlt).differentiableAt
      exact hd.continuousAt.comp (f := fun v : ℝ => ((3 : ℝ) : ℂ) + v * I)
        (by fun_prop : Continuous (fun v : ℝ => ((3 : ℝ) : ℂ) + v * I)).continuousAt
    exact (continuous_const.mul hcont).measurable.inv
  M := (CMTower.inverse_bound T hσ (by norm_num)).choose
  line_bound := (CMTower.inverse_bound T hσ (by norm_num)).choose_spec
  line_tendsto s hs := CMTower.inverse_tendsto T (by rw [hs]; exact hσ) (by rw [hs]; norm_num)

/-- **The renormalized photon tower is a signal tower for `η₀`.** -/
def SignalTower.ofPhoton (P : PhotonSignalTower) : SignalTower η₀ where
  G := P.G
  line_measurable k := by
    have hre : ∀ y : ℝ, (((3 : ℝ) : ℂ) + y * I).re = 3 := fun y => by simp
    have hR : Continuous fun y : ℝ => P.R k (((3 : ℝ) : ℂ) + y * I) := by
      simpa using P.line_continuous k
    have hEc : Continuous fun y : ℝ => E (((3 : ℝ) : ℂ) + y * I) :=
      E_differentiable.continuous.comp (by fun_prop)
    exact (hEc.div hR fun y => norm_pos_iff.mp (P.δ_pos.trans_le (P.line_lower k _ (hre y)))).measurable
  M := 15 / P.δ
  line_bound := Eventually.of_forall fun k s hs => P.norm_G_le k hs
  line_tendsto s hs := P.inverse_tendsto hs

/-- The photon tower's window bounds (windows `N_k → ∞`) are signal-tower window bounds. -/
theorem windowBound_ofPhoton (P : PhotonSignalTower) {c t ω B X : ℝ}
    (h : ∀ k, P.WindowBoundShift k c t ω B X) : (SignalTower.ofPhoton P).WindowBound c t ω B X := by
  intro x hx
  filter_upwards [(tendsto_natCast_atTop_atTop.comp P.N_tendsto).eventually_ge_atTop x] with k hk
  exact h k x hx hk

/-! ## OpenAI at `½`, the whole family -/

/-- **Window bounds at `½` for every family member fill OpenAI's contract at `½`.** -/
theorem uniformCommonProbe_half (c : ℝ)
    (tower : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → SignalTower η)
    (hwin : ∀ η hp, ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ (tower η hp).WindowBound c 0 ω B X) :
    UniformCommonProbeAt (1 / 2) c := by
  have hsig : ∀ ω : ℝ, 0 < ω → ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
      signal η (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ ((1 / 2 : ℝ) + c + ω)) := by
    intro ω hω η hp
    obtain ⟨B, X, hX, h⟩ := hwin η hp ω hω
    exact (tower η hp).signal_isBigO hX h
  intro hb
  exact ⟨(beta - 1 / 2) / 2, 1, by linarith, by linarith, one_pos,
    contract_of_probePair (probePair_of_signal_small (fun η hp => hsig _ (by linarith) η hp))⟩

/-- **GRH for OpenAI's whole Hecke family on `Re s > ½`**, from the towers. -/
theorem hecke_family_ne_zero_of_towers (c : ℝ)
    (tower : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → SignalTower η)
    (hwin : ∀ η hp, ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ (tower η hp).WindowBound c 0 ω B X)
    (χ : Character) {s : ℂ} (hs : 1 / 2 < s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) :
    LFunction χ s ≠ 0 :=
  hecke_ne_zero_of_probe_at le_rfl (by norm_num) (uniformCommonProbe_half c tower hwin) χ s hs hpole

/-- **RH from the towers**, through OpenAI's chain at `½`. -/
theorem riemannHypothesis_of_towers (c : ℝ)
    (tower : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → SignalTower η)
    (hwin : ∀ η hp, ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ (tower η hp).WindowBound c 0 ω B X) :
    RiemannHypothesis :=
  CMTower.riemannHypothesis_of_zeta_ne_zero fun s hs =>
    rh_of_probe_half (uniformCommonProbe_half c tower hwin) s hs

end Bridge.HalfConnect

end

end OAI

#print axioms OAI.Bridge.HalfConnect.SignalTower.signalShift_tendsto
#print axioms OAI.Bridge.HalfConnect.uniformCommonProbe_half
#print axioms OAI.Bridge.HalfConnect.hecke_family_ne_zero_of_towers
#print axioms OAI.Bridge.HalfConnect.riemannHypothesis_of_towers
