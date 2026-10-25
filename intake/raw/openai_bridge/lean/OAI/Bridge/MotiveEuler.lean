import OAI.Bridge.ForceHalf
import OAI.Bridge.EulerClauseTheta
import OAI.NumberTheory.DirichletL.CubicSieve.CutoffOrders
import OAI.NumberTheory.DirichletL.Arithmetic.IdealMobius

/-!
# The 2/3 wall of OpenAI's Euler correction is the chapter 9 motive's L-function (2026-10-20)

OpenAI's local Euler correction at an unramified prime, at the principal point `v = w = 1`,
`z = 1/6`, is `unramifiedClosed Q A η 1 x 1 (1/6)`. It has the coordinates
`R = A·Q^{3−6x}` and `D = η·Q^{−x}`, where `A = conj(angularFactor p)⁶ · η(p)⁶`
(`actualAPhase`).

* `unramifiedClosed_motive`: the local factor is exactly
  `(1 − Q⁻²) · (1 − R)⁻¹ · (1 − Q⁻¹(R − D)/(1 − D))`.
* `actualAPhase_unit`: `A` depends only on the ideal `(p)`. So `λ(𝔭) = (p/|p|)⁶` is an
  unramified Hecke character of `ℚ(ω)` with infinity type 6. Classically it is the unitarized
  `ψ₂₇⁶`, the sixth power of the chapter 9 CM character (equivalently the cube of the Ω-motive's
  `ψ²`). Hence `∏_𝔭 (1 − R)⁻¹ = L_S(λ̄η⁶, 6s − 3)`, a Hecke L-function evaluated at `w = 6s − 3`.
* `residual_bound`, `residual_summable`: the remaining factor has defect at most `4·Q^{−γ₁(θ)}`
  with `γ₁(θ) = min(6θ − 2, 1 + θ)`. It is summable over prime ideals for every `θ > 1/2`.

So OpenAI's `2/3` is the line `Re w = 1`, the edge of that L-function's critical strip. With the
L-factor taken out, everything else in `H` converges absolutely down to `½`.

* `nonzero_of_probe_bounds_motive`, `beta_le_of_probe_motive`, `rh_of_probe_motive_half`: OpenAI's
  detector never uses `‖H − 1‖ ≤ ½` below `7/8`. It uses it only above `7/8`, together with
  `H(ρ) ≠ 0` at the zero being detected. The loosened contract `PrimitiveContractMotive` asks for
  exactly that. It allows `H = L(λ̄η⁶, 6s − 3) · G`, and it is implied by OpenAI's form
  (`contractAt_imp_motive`).

Below `2/3`, the Euler clause therefore becomes a no-common-zero condition:
`L(λ̄η⁶, 6ρ − 3) ≠ 0` at each zero `ρ` of `L(η, ·)`. For `Re ρ > 7/12` this is implied by GRH for the
motive's Hecke L-functions. The line `Re ρ = 7/12` is that L-function's critical line. Hecke's
continuation of `L(λ̄η⁶, w)` to an entire function is classical and is not formalized here. Not done
here: the `tprod` analyticity of the residual product below `2/3`. It follows from
`residual_summable` by the same argument as `EulerClauseTheta.globalCorrection_theta_analytic`.
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical BigOperators

namespace Bridge.MotiveEuler
open SevenEighths SevenEighths.ProbeEuler SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum
open SevenEighths.HeckeSignal SevenEighths.Continuation Bridge.Socket Bridge.ForceHalf
local notation "O" => ActualEisensteinCubic.O

/-! ## 1. The local factorization -/

/-- **OpenAI's local Euler factor splits off the motive's Euler factor `(1 − R)⁻¹`.** -/
theorem unramifiedClosed_motive (Q : ℝ) (hQ : 1 < Q) (A eta x : ℂ)
    (hR : 1 - A * (Q : ℂ) ^ (3 - 6 * x) ≠ 0) (hD : 1 - eta * (Q : ℂ) ^ (-x) ≠ 0) :
    unramifiedClosed Q A eta 1 x 1 (1 / 6) =
      (1 - (Q : ℂ)⁻¹ ^ 2) / (1 - A * (Q : ℂ) ^ (3 - 6 * x)) *
        (1 - (Q : ℂ)⁻¹ * (A * (Q : ℂ) ^ (3 - 6 * x) - eta * (Q : ℂ) ^ (-x)) /
          (1 - eta * (Q : ℂ) ^ (-x))) := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  have hQ1 : (1 : ℂ) - (Q : ℂ)⁻¹ ≠ 0 := by
    intro h
    have : (Q : ℂ)⁻¹ = 1 := by linear_combination -h
    have : (Q : ℂ) = 1 := by simpa using congrArg (·⁻¹) this
    have : Q = 1 := by exact_mod_cast this
    linarith
  have hV : (Q : ℂ) ^ (-6 * (1 / 6 : ℂ)) = (Q : ℂ)⁻¹ := by
    rw [show -6 * (1 / 6 : ℂ) = -1 by ring, Complex.cpow_neg_one]
  have hW : (Q : ℂ) ^ (-(1 : ℂ)) = (Q : ℂ)⁻¹ := Complex.cpow_neg_one _
  have hK : (Q : ℂ) ^ (-x - 1) = (Q : ℂ) ^ (-x) * (Q : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hQ0, Complex.cpow_one, div_eq_mul_inv]
  have hRc : (Q : ℂ) ^ (4 - 6 * x - 6 * (1 / 6 : ℂ)) = (Q : ℂ) ^ (3 - 6 * x) := by
    congr 1; ring
  unfold unramifiedClosed coordV coordR coordW coordD coordK
  simp only [hV, hW, hK, hRc, star_one, mul_one, one_mul]
  unfold ProbeLocal.continuedCorrection markedFactor
  generalize (Q : ℂ) ^ (-x) = X at hD ⊢
  generalize (Q : ℂ) ^ (3 - 6 * x) = Y at hR ⊢
  have hQm : (Q : ℂ) - 1 ≠ 0 := by
    intro h
    have : (Q : ℂ) = 1 := by linear_combination h
    have : Q = 1 := by exact_mod_cast this
    linarith
  field_simp
  ring

/-! ## 2. The angle character is unramified -/

/-- A unit's angle is a sixth root of unity. -/
lemma angularFactor_unit_pow_six (u : Oˣ) : FiniteGaussPhase.angularFactor (u : O) ^ 6 = 1 := by
  rw [← SevenEighths.ProbePhysical.angularFactor_pow, OAI.CanonicalUnitEuler.unit_pow_six]
  exact SevenEighths.ProbePhysical.angularFactor_one

/-- **`A` sees only the ideal.** `A(u·p) = A(p)` for every unit `u`, since the angle's sixth power and
the unit-trivial character both forget units. So `λ(𝔭) = (p/|p|)⁶` is an unramified Hecke
character. -/
theorem actualAPhase_unit (eta : Character) (u : Oˣ) (p : O) :
    ProbeEuler.actualAPhase eta ((u : O) * p) = ProbeEuler.actualAPhase eta p := by
  unfold ProbeEuler.actualAPhase
  have hang : star (FiniteGaussPhase.angularFactor ((u : O) * p)) ^ 6 =
      star (FiniteGaussPhase.angularFactor p) ^ 6 := by
    rw [OAI.CompletedGauss.angularFactor_mul, star_mul, mul_pow,
      ← star_pow (FiniteGaussPhase.angularFactor (u : O)) 6, angularFactor_unit_pow_six,
      star_one, mul_one]
  have hco : elementCoeff eta ((u : O) * p) = elementCoeff eta p := by
    unfold elementCoeff
    rw [map_mul, map_mul, eta.unit_trivial u, one_mul]
  rw [hang, hco]

/-! ## 3. The residual converges down to `½` -/

/-- Decay exponent of the residual factor. -/
def gam1 (θ : ℝ) : ℝ := min (6 * θ - 2) (1 + θ)

lemma gam1_gt_one {θ : ℝ} (hθ : 1 / 2 < θ) : 1 < gam1 θ := lt_min (by linarith) (by linarith)

/-- **Per-prime residual bound.** For `Re x ≥ θ ≥ ½`, `Q ≥ 4`, `‖A‖, ‖η‖ ≤ 1`:
`‖Q⁻¹(R − D)/(1 − D)‖ ≤ 4·Q^{−γ₁(θ)}`. -/
theorem residual_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (Q : ℝ) (hQ : 4 ≤ Q) (A eta x : ℂ)
    (hA : ‖A‖ ≤ 1) (he : ‖eta‖ ≤ 1) (hx : θ ≤ x.re) :
    ‖(Q : ℂ)⁻¹ * (A * (Q : ℂ) ^ (3 - 6 * x) - eta * (Q : ℂ) ^ (-x)) /
        (1 - eta * (Q : ℂ) ^ (-x))‖ ≤ 4 * Q ^ (-(gam1 θ)) := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hRn : ‖A * (Q : ℂ) ^ (3 - 6 * x)‖ ≤ Q ^ (3 - 6 * θ) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ0]
    have : (3 - 6 * x).re = 3 - 6 * x.re := by simp
    rw [this]
    calc ‖A‖ * Q ^ (3 - 6 * x.re) ≤ 1 * Q ^ (3 - 6 * x.re) :=
          mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hQ0.le _)
      _ ≤ Q ^ (3 - 6 * θ) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hDn : ‖eta * (Q : ℂ) ^ (-x)‖ ≤ Q ^ (-θ) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hQ0, Complex.neg_re]
    calc ‖eta‖ * Q ^ (-x.re) ≤ 1 * Q ^ (-x.re) :=
          mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hQ0.le _)
      _ ≤ Q ^ (-θ) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hhalf : Q ^ (-θ) ≤ 1 / 2 := by
    calc Q ^ (-θ) ≤ Q ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      _ ≤ 4 ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hQ0.le, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hQ (by norm_num))
      _ = 1 / 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hden : 1 / 2 ≤ ‖1 - eta * (Q : ℂ) ^ (-x)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (eta * (Q : ℂ) ^ (-x))
    rw [norm_one] at h
    linarith
  have hqn : ‖(Q : ℂ)⁻¹‖ = Q ^ (-1 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ0, Real.rpow_neg_one]
  have hm6 : gam1 θ ≤ 6 * θ - 2 := min_le_left _ _
  have hm1 : gam1 θ ≤ 1 + θ := min_le_right _ _
  have hg6 : Q ^ (-1 : ℝ) * Q ^ (3 - 6 * θ) ≤ Q ^ (-(gam1 θ)) := by
    rw [← Real.rpow_add hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hg1 : Q ^ (-1 : ℝ) * Q ^ (-θ) ≤ Q ^ (-(gam1 θ)) := by
    rw [← Real.rpow_add hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hnum : ‖(Q : ℂ)⁻¹ * (A * (Q : ℂ) ^ (3 - 6 * x) - eta * (Q : ℂ) ^ (-x))‖ ≤
      2 * Q ^ (-(gam1 θ)) := by
    rw [norm_mul, hqn]
    have ht := norm_sub_le (A * (Q : ℂ) ^ (3 - 6 * x)) (eta * (Q : ℂ) ^ (-x))
    have hq0 : 0 ≤ Q ^ (-1 : ℝ) := Real.rpow_nonneg hQ0.le _
    nlinarith [mul_le_mul_of_nonneg_left ht hq0, mul_le_mul_of_nonneg_left hRn hq0,
      mul_le_mul_of_nonneg_left hDn hq0]
  rw [norm_div]
  have hpos : 0 < ‖1 - eta * (Q : ℂ) ^ (-x)‖ := by linarith
  rw [div_le_iff₀ hpos]
  have hg0 : 0 ≤ Q ^ (-(gam1 θ)) := Real.rpow_nonneg hQ0.le _
  nlinarith

/-- The residual defects are summable over prime ideals for every `θ > ½`. -/
theorem residual_summable {θ : ℝ} (hθ : 1 / 2 < θ) :
    Summable (fun P : SevenEighths.ProbePhysical.PrimeIdeal =>
      4 * (Ideal.absNorm P.val : ℝ) ^ (-(gam1 θ))) := by
  have hg : 1 < (((gam1 θ : ℝ) : ℂ)).re := by simpa using gam1_gt_one hθ
  have h := (CubicEisenstein.fullIdealWeight_summable_norm ((gam1 θ : ℝ) : ℂ) hg).comp_injective
    (Subtype.val_injective : Function.Injective (fun P : SevenEighths.ProbePhysical.PrimeIdeal => P.val))
  apply (h.mul_left 4).congr
  intro P
  change 4 * ‖CubicEisenstein.fullIdealWeight ((gam1 θ : ℝ) : ℂ) P.val‖ = _
  unfold CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero, ite_false]
  rw [Complex.norm_natCast_cpow_of_pos
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero))]
  simp

/-- The motive's own Euler factor stops converging absolutely at exactly `2/3`:
`‖R‖ ≤ Q^{3−6θ}`, and `6θ − 3 > 1 ↔ θ > 2/3`, while the residual's exponent satisfies
`6θ − 2 > 1 ↔ θ > ½`. -/
theorem walls (θ : ℝ) : (1 < 6 * θ - 3 ↔ 2 / 3 < θ) ∧ (1 < gam1 θ ↔ 1 / 2 < θ) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => ?_, gam1_gt_one⟩⟩
  have := min_le_left (6 * θ - 2) (1 + θ)
  unfold gam1 at h
  linarith

/-! ## 4. The detector needs `H ≠ 0` only at the zero it detects -/

/-- OpenAI's probe-to-nonvanishing step with the Euler bound required only above `7/8`, plus
`H(ρ) ≠ 0`. -/
theorem nonzero_of_probe_bounds_motive (θ : ℝ) (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999/48000)
    (χ : Character) (H : ℂ → ℂ) (J : ℝ → ℂ)
    (β ω σ c : ℝ) (hω0 : 0 < ω)
    (hH : AnalyticOnNhd ℂ H {s : ℂ | θ < s.re})
    (hb7 : ∀ s : ℂ, 41999/48000 < s.re → ‖H s - 1‖ ≤ 1 / 2)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)))
    (herror : (fun x => J x - signal χ H c x) =O[atTop] (fun x : ℝ => x ^ (β + c - σ)))
    {ρ : ℂ} (hρ : β - margin θ β ω σ < ρ.re) (hHρ : H ρ ≠ 0)
    (hpole : ρ ≠ 1 ∨ χ.residue ≠ 1) (hβ2 : β - margin θ β ω σ < 2) : LFunction χ ρ ≠ 0 := by
  have _ := hθ0
  have _ := hθ
  have hH7 : AnalyticOnNhd ℂ H {s : ℂ | 41999/48000 < s.re} :=
    hH.mono (fun s hs => by simp only [Set.mem_ofPred_eq] at hs ⊢; linarith)
  have hHd := hH7.differentiableOn
  set a := β - margin θ β ω σ with ha
  have hboundary : θ < a := boundary_gt hω0
  have hH' : AnalyticOnNhd ℂ H {s : ℂ | a < s.re} := hH.mono (fun s hs => lt_trans hboundary hs)
  have htop : signal χ H c =O[atTop] (fun x : ℝ => x ^ (a + c)) := by
    have h := common_signal_bound J (signal χ H c) (θ + c + ω) (β + c - σ) hJ herror
    rw [max_exponents θ β ω σ c] at h
    have hexp : a + c = β + c - margin θ β ω σ := by rw [ha]; ring
    simpa only [hexp] using h
  apply nonzero_of_regularized_signal _ 1 c (LFunction χ) (regularL χ) (targetRegularizer χ)
    (gaussianMultiplier H) (signal χ H c)
    ((Complex.analyticOnNhd_univ_iff_differentiable.mpr (regularL_entire χ)).mono (Set.subset_univ _))
    ((Complex.analyticOnNhd_univ_iff_differentiable.mpr (targetRegularizer_entire χ)).mono
      (Set.subset_univ _))
    (gaussianMultiplier_analytic hH') (signal_locallyIntegrable χ H hHd hb7 c) htop
    (signal_rapidDecayAtZero χ H hHd hb7 c) _ hρ _ (targetRegularizer_ne_zero χ hpole)
    (mul_ne_zero (Complex.exp_ne_zero _) hHρ)
  · intro s hs
    have hs1 : 1 < s.re := (le_max_right a 1).trans_lt hs
    have h0 : s ≠ 0 := by intro h; norm_num [h] at hs1
    have h1 : s ≠ 1 := by intro h; norm_num [h] at hs1
    rw [regularL_eq χ h0 (Or.inl h1), signalMellin_eq_amplitude χ H hHd hb7 c a hβ2 htop hs]
    unfold amplitude quotient gaussianMultiplier
    rw [HeckeReciprocal.reciprocal_eq_inv χ h0 h1]
    have hn := LFunction_ne_zero_of_one_lt_re χ hs1
    field_simp
  · apply regularL_eq χ _ hpole
    intro h
    rw [h] at hρ
    norm_num at hρ
    linarith

/-- **The loosened contract.** `H` is analytic right of `θ`, within `½` of `1` only right of `7/8`,
and nonzero at every zero of the target's L-function right of `θ`. A motive factor
`L(λ̄η⁶, 6s − 3)` is allowed. -/
def PrimitiveContractMotive (θ c ω σ : ℝ) : Prop :=
  ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
    ∃ (χ : Character) (H : ℂ → ℂ) (J : ℝ → ℂ),
      (∀ I, idealCoeff χ I = if IsCoprime I χ.modulus then idealCoeff η I else 0) ∧
      AnalyticOnNhd ℂ H {s : ℂ | θ < s.re} ∧
      (∀ s : ℂ, 41999/48000 < s.re → ‖H s - 1‖ ≤ 1 / 2) ∧
      (∀ s : ℂ, θ < s.re → LFunction η s = 0 → H s ≠ 0) ∧
      J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)) ∧
      (fun x => J x - signal χ H c x) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ))

def UniformCommonProbeMotive (θ c : ℝ) : Prop :=
  θ < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - θ ∧ 0 < σ ∧ PrimitiveContractMotive θ c ω σ

/-- OpenAI's form of the contract implies the loosened one. -/
theorem contractAt_imp_motive {θ c ω σ : ℝ} (hθ : θ ≤ 41999/48000) (h : PrimitiveContractAt θ c ω σ) :
    PrimitiveContractMotive θ c ω σ := by
  intro η hp
  obtain ⟨χ, H, J, hmask, hH, hb, hJ, herr⟩ := h η hp
  refine ⟨χ, H, J, hmask, hH, fun s hs => hb s (by linarith), fun s hs _ => ?_, hJ, herr⟩
  intro h0
  have := hb s hs
  rw [h0, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem uniformAt_imp_motive {θ c : ℝ} (hθ : θ ≤ 41999/48000) (h : UniformCommonProbeAt θ c) :
    UniformCommonProbeMotive θ c := by
  intro hb
  obtain ⟨ω, σ, h1, h2, h3, h4⟩ := h hb
  exact ⟨ω, σ, h1, h2, h3, contractAt_imp_motive hθ h4⟩

/-- **Everything after the loosened contract.** -/
theorem beta_le_of_probe_motive {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999/48000)
    (h : UniformCommonProbeMotive θ c) : beta ≤ θ := by
  by_contra hn
  obtain ⟨ω, σ, hω0, hω, hσ, hcontract⟩ := h (lt_of_not_ge hn)
  have hmargin := margin_pos hω hσ
  have hgap := margin_le_gap θ beta ω σ
  obtain ⟨η, ρ, hp, hhalf, hle1, hpole, hz, hnear⟩ :=
    HeckePrimitiveSupremum.exists_primitive_zero_near_beta hmargin (by linarith)
  obtain ⟨χ, H, J, hmask, hH, hb7, hHz, hJ, herr⟩ := hcontract η hp
  have hχpole : ρ ≠ 1 ∨ χ.residue ≠ 1 := by
    rcases hpole with h1 | hη
    · exact Or.inl h1
    · exact Or.inr (fun hc => hη ((HeckeFiniteDeletion.principal_iff_of_mask χ η hmask).mp hc))
  have hzχ : LFunction χ ρ = 0 := by
    rw [HeckeFiniteDeletion.LFunction_eq_of_mask_nonpole χ η hmask (by linarith) hχpole,
      hz, zero_mul]
  have hρθ : θ < ρ.re := lt_trans (boundary_gt hω0) hnear
  exact (nonzero_of_probe_bounds_motive θ hθ0 hθ χ H J beta ω σ c hω0 hH hb7 hJ herr hnear
    (hHz ρ hρθ hz) hχpole (by linarith [beta_le_one])) hzχ

theorem zeta_ne_zero_of_probe_motive {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999/48000)
    (h : UniformCommonProbeMotive θ c) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 := by
  by_cases h1 : s = 1
  · simpa [h1] using riemannZeta_one_ne_zero
  by_cases hge : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hge
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
  have hH := LFunction_ne_zero_of_beta_lt (HeckeDirichlet.character (1 : DirichletCharacter ℂ 1))
    ((beta_le_of_probe_motive hθ0 hθ h).trans_lt hs) (Or.inl h1)
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0 h1] at hH
  have h' := (mul_ne_zero_iff.mp hH).1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h'

/-- **RH from the loosened contract at `½`.** -/
theorem rh_of_probe_motive_half {c : ℝ} (h : UniformCommonProbeMotive (1 / 2) c) (s : ℂ)
    (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_motive le_rfl (by norm_num) h s hs

end Bridge.MotiveEuler

end

end OAI
