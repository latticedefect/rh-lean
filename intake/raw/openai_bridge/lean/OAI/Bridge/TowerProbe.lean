import OAI.Bridge.HalfConnect

/-!
# The tower probe at `½`: hidden zeros and visible zeros (2026-10-20)

At level `p` the tower's probe `J_p` is the level's own signal (`HalfConnect.SignalTower.signalShift`, time 0),
written through its explicit formula as a sum over the level's zeros `ρ = β + iγ`:

`J_p(x) = x^c · (Σ_ρ r_ρ e^{(ρ − 5/6)²} x^ρ + rest_p(x))`.

* **Low bound (unitarity).** A zero on the line contributes `|x^ρ| = x^{½}`.
* **Hidden zeros (`hidden_zero_le`, proved).** OpenAI's Gaussian gives a zero at height `γ` the weight
  `e^{(β − 5/6)² − γ²}`. For `x ≤ N_p` it is harmless at `½`, whatever its real part, once
  `γ² ≥ (β − 5/6)² + (β − ½) log N_p`. So the level sees only zeros below height about `√(log N_p)`. Those are
  deep inside the converged region (`|R_k − L_*|` is small up to height about `√p`; `PHOTON_RESULTS.md`).
  Every zero above the front, on or off the line, is hidden.
* **Visible zeros (`visible_zero_le`, proved).** A zero with `β ≤ ½` (and `0 ≤ β`) contributes at most
  `3·x^{½}`.
* `TowerZeros.windowBound` (**proved**): the explicit formula, bounded weights and visible zeros on the line
  give the window bound at `½`.
* `riemannHypothesis_of_photon_towerZeros` and `hecke_family_of_towerZeros` (**proved**): through
  `HalfConnect` and OpenAI's chain at `½`, Mathlib's `RiemannHypothesis` and GRH for the Hecke family.

The content is `TowerZeros.visible_on_line`: **each level's visible zeros lie on the line**. At level `p`
these are the zeros below height `√(log N_p)`. As `p → ∞` the visible height grows without bound, so the
condition over all levels is RH (`photon_towerZeros_exists`, open). The explicit formula and the weight
bound (`explicit`, `r_sum`, `rest_bound`) are the level's residue theorem: standard, but not yet formalized here.
-/

namespace OAI

noncomputable section
open Filter Topology Complex Asymptotics
open scoped Real

namespace Bridge.TowerProbe
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal
open Bridge.HalfConnect Bridge.PhotonSignal Bridge.Hurwitz

/-- The size of a zero's Gaussian-weighted term `e^{(ρ − 5/6)²} x^ρ`. -/
theorem norm_zero_term {ρ : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖Complex.exp ((ρ - 5 / 6) ^ 2) * (x : ℂ) ^ ρ‖ =
      Real.exp ((ρ.re - 5 / 6) ^ 2 - ρ.im ^ 2 + ρ.re * Real.log x) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.rpow_def_of_pos hx,
    ← Real.exp_add]
  congr 1
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num
  ring

/-- **A hidden zero is harmless at `½`**, whatever its real part, once it is high enough. -/
theorem hidden_zero_le {ρ : ℂ} {x N : ℝ} (hx : 1 ≤ x) (hxN : x ≤ N) (hβ : 1 / 2 ≤ ρ.re)
    (hhid : (ρ.re - 5 / 6) ^ 2 + (ρ.re - 1 / 2) * Real.log N ≤ ρ.im ^ 2) :
    ‖Complex.exp ((ρ - 5 / 6) ^ 2) * (x : ℂ) ^ ρ‖ ≤ 3 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  rw [norm_zero_term hx0]
  have hlog : Real.log x ≤ Real.log N := Real.log_le_log hx0 hxN
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp : (ρ.re - 5 / 6) ^ 2 - ρ.im ^ 2 + ρ.re * Real.log x ≤ 1 / 2 * Real.log x := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ ρ.re - 1 / 2)]
  calc Real.exp _ ≤ Real.exp (1 / 2 * Real.log x) := Real.exp_le_exp.mpr hexp
    _ = x ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hx0]; ring_nf
    _ ≤ 3 * x ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg hx0.le (1 / 2 : ℝ)]

/-- **A visible zero on (or left of) the line contributes at most `3·x^{½}`.** -/
theorem visible_zero_le {ρ : ℂ} {x : ℝ} (hx : 1 ≤ x) (hβ0 : 0 ≤ ρ.re) (hβ : ρ.re ≤ 1 / 2) :
    ‖Complex.exp ((ρ - 5 / 6) ^ 2) * (x : ℂ) ^ ρ‖ ≤ 3 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  rw [norm_zero_term hx0]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : (ρ.re - 5 / 6) ^ 2 - ρ.im ^ 2 + ρ.re * Real.log x ≤ 1 + 1 / 2 * Real.log x := by
    nlinarith [sq_nonneg ρ.im, mul_le_mul_of_nonneg_right hβ hlog0]
  calc Real.exp _ ≤ Real.exp (1 + 1 / 2 * Real.log x) := Real.exp_le_exp.mpr h1
    _ = Real.exp 1 * x ^ (1 / 2 : ℝ) := by rw [Real.exp_add, Real.rpow_def_of_pos hx0]; ring_nf
    _ ≤ 3 * x ^ (1 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
        exact (Real.exp_one_lt_d9.trans (by norm_num)).le

/-- **The tower's zeros at each level.** The level's signal is given by its explicit formula over its zeros
in the critical strip, plus a rest. Weights are bounded, and the visible zeros lie on the line. -/
structure TowerZeros {η : Character} (T : SignalTower η) (c : ℝ) where
  N : ℕ → ℕ
  N_tendsto : Tendsto N atTop atTop
  ι : ℕ → Type
  [fin : ∀ k, Fintype (ι k)]
  ρ : ∀ k, ι k → ℂ
  r : ∀ k, ι k → ℂ
  rest : ℕ → ℝ → ℂ
  explicit : ∀ k, ∀ x : ℝ, 1 ≤ x → x ≤ N k →
    T.signalShift k c 0 x = (x : ℂ) ^ (c : ℂ) *
      ((∑ j, r k j * (Complex.exp ((ρ k j - 5 / 6) ^ 2) * (x : ℂ) ^ ρ k j)) + rest k x)
  M : ℝ
  r_sum : ∀ k, ∑ j, ‖r k j‖ ≤ M
  rest_bound : ∀ k, ∀ x : ℝ, 1 ≤ x → x ≤ N k → ‖rest k x‖ ≤ M * x ^ (1 / 2 : ℝ)
  strip : ∀ k j, 0 ≤ (ρ k j).re ∧ (ρ k j).re ≤ 1
  /-- **The content: the zeros the level can see lie on the line.** -/
  visible_on_line : ∀ k j, ((ρ k j).im) ^ 2 <
      ((ρ k j).re - 5 / 6) ^ 2 + ((ρ k j).re - 1 / 2) * Real.log (N k) → (ρ k j).re ≤ 1 / 2

attribute [instance] TowerZeros.fin

namespace TowerZeros

variable {η : Character} {T : SignalTower η} {c : ℝ} (Z : TowerZeros T c)

/-- Every zero's term is at most `3·x^{½}` on the window: visible zeros by the line, hidden ones by the
Gaussian. -/
theorem zero_term_le (k : ℕ) (j : Z.ι k) {x : ℝ} (hx : 1 ≤ x) (hxN : x ≤ Z.N k) :
    ‖Complex.exp ((Z.ρ k j - 5 / 6) ^ 2) * (x : ℂ) ^ Z.ρ k j‖ ≤ 3 * x ^ (1 / 2 : ℝ) := by
  by_cases hv : ((Z.ρ k j).im) ^ 2 <
      ((Z.ρ k j).re - 5 / 6) ^ 2 + ((Z.ρ k j).re - 1 / 2) * Real.log (Z.N k)
  · exact visible_zero_le hx (Z.strip k j).1 (Z.visible_on_line k j hv)
  · by_cases hβ : (Z.ρ k j).re ≤ 1 / 2
    · exact visible_zero_le hx (Z.strip k j).1 hβ
    · exact hidden_zero_le hx hxN (by linarith) (not_lt.mp hv)

/-- **The window bound at `½`** for the tower. -/
theorem windowBound (ω : ℝ) (hω : 0 ≤ ω) : T.WindowBound c 0 ω (4 * Z.M) 1 := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  filter_upwards [(tendsto_natCast_atTop_atTop.comp Z.N_tendsto).eventually_ge_atTop x] with k hk
  rw [Z.explicit k x hx hk, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.ofReal_re]
  have hsum : ‖∑ j, Z.r k j * (Complex.exp ((Z.ρ k j - 5 / 6) ^ 2) * (x : ℂ) ^ Z.ρ k j)‖ ≤
      Z.M * (3 * x ^ (1 / 2 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖Z.r k j * (Complex.exp ((Z.ρ k j - 5 / 6) ^ 2) * (x : ℂ) ^ Z.ρ k j)‖
        ≤ ∑ j, ‖Z.r k j‖ * (3 * x ^ (1 / 2 : ℝ)) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (Z.zero_term_le k j hx hk) (norm_nonneg _)
      _ = (∑ j, ‖Z.r k j‖) * (3 * x ^ (1 / 2 : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ Z.M * (3 * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (Z.r_sum k) (by positivity)
  have hrest := Z.rest_bound k x hx hk
  have hhalf : x ^ (1 / 2 : ℝ) ≤ x ^ ((1 / 2 : ℝ) + ω) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hM : 0 ≤ Z.M := le_trans (Finset.sum_nonneg fun j _ => norm_nonneg _) (Z.r_sum k)
  calc x ^ c * ‖(∑ j, Z.r k j * (Complex.exp ((Z.ρ k j - 5 / 6) ^ 2) * (x : ℂ) ^ Z.ρ k j)) +
        Z.rest k x‖
      ≤ x ^ c * (Z.M * (3 * x ^ (1 / 2 : ℝ)) + Z.M * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hsum hrest))
          (Real.rpow_nonneg hx0.le _)
    _ = 4 * Z.M * (x ^ c * x ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 4 * Z.M * (x ^ c * x ^ ((1 / 2 : ℝ) + ω)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hx0.le _))
          (by positivity)
    _ = 4 * Z.M * x ^ ((1 / 2 : ℝ) + c + ω) := by
        rw [← Real.rpow_add hx0]; ring_nf

end TowerZeros

/-- **RH at `½` from the photon tower's zeros**, through OpenAI's chain. -/
theorem riemannHypothesis_of_photon_towerZeros (P : PhotonSignalTower) (c : ℝ)
    (Z : TowerZeros (SignalTower.ofPhoton P) c) : RiemannHypothesis := by
  apply riemannHypothesis_of_eta0_signal c
  intro ω hω
  exact (SignalTower.ofPhoton P).signal_isBigO one_pos (Z.windowBound ω hω.le)

/-- **GRH for OpenAI's whole Hecke family** from a tower with visible zeros on the line for every
character. -/
theorem hecke_family_of_towerZeros (c : ℝ)
    (tower : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → SignalTower η)
    (Z : ∀ η hp, TowerZeros (tower η hp) c) (χ : Character) {s : ℂ} (hs : 1 / 2 < s.re)
    (hpole : s ≠ 1 ∨ χ.residue ≠ 1) : LFunction χ s ≠ 0 :=
  hecke_family_ne_zero_of_towers c tower
    (fun η hp ω hω => ⟨4 * (Z η hp).M, 1, one_pos, (Z η hp).windowBound ω hω.le⟩) χ hs hpole

/-- **The target (open).** A renormalized photon tower whose visible zeros lie on the line at every level.
The visible height at level `p` is about `√(log N_p)`, which grows without bound, so this is RH. -/
theorem photon_towerZeros_exists : ∃ P : PhotonSignalTower, Nonempty (TowerZeros (SignalTower.ofPhoton P) 0) := by
  sorry

/-- **RH at `½`**, conditional on the open target. -/
theorem riemannHypothesis_at_half : RiemannHypothesis := by
  obtain ⟨P, ⟨Z⟩⟩ := photon_towerZeros_exists
  exact riemannHypothesis_of_photon_towerZeros P 0 Z

end Bridge.TowerProbe

end

end OAI

#print axioms OAI.Bridge.TowerProbe.hidden_zero_le
#print axioms OAI.Bridge.TowerProbe.visible_zero_le
#print axioms OAI.Bridge.TowerProbe.TowerZeros.windowBound
#print axioms OAI.Bridge.TowerProbe.riemannHypothesis_of_photon_towerZeros
#print axioms OAI.Bridge.TowerProbe.hecke_family_of_towerZeros
