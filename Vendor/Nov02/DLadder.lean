-- VENDORED from intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean@eb441684 (whole file except the chunks of the pasted duplicates (config spans); commit eb441684, Theta_E8 = E4, Z_E8 = 240 2^-s zeta(s) zeta(s-3) and the E8 lines): the module laid out at Gate A as Plans.Nov02.DLadder, minus the
-- declarations frozen in ['Def_RH_DLadder'], namespaces {'RH.Plans.WeilCS': 'RH.WeilCS', 'RH.Plans.E8Hodge': 'RH.E8Hodge', 'RH.Plans.HodgeRealisation': 'RH.HodgeRealisation', 'RH.Plans.NaturalHodge': 'RH.NaturalHodge', 'RH.Plans.E8Absorption': 'RH.E8Absorption', 'RH.Plans.DLadder': 'RH.DLadder', 'RH.Plans.CascadeBridge': 'RH.CascadeBridge', 'RH.Plans.Hum167': 'RH.Hum167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit29. Do not edit; regenerate.
import Vendor.Nov02.E8Absorption
import Mathlib
import Definitions.Def_RH_DLadder
import Definitions.Def_RH_E8Absorption

/-!
# The D-ladder: `Θ_{E8} = E₄`, `Z_{E8}(s) = 240·2^{-s} ζ(s) ζ(s−3)`, and the ℤⁿ rungs (2026-11-02)
Tom: "E8/D-ladder (Θ_E8 = E₄, then D = 4, 2) this is RH in my mind.. deploy"

Mathlib only; pure trio (`propext`, `Classical.choice`, `Quot.sound`) by `lean_verify` on the final theorem of each
block. No unproved steps, no native evaluation (`decide +kernel` only for `bernoulli 4 = -1/30`, as in Mathlib). Intake file:
the part of `E8Absorption.lean` that is needed (Gram equivalence, `ThetaData`/`thetaFE` machinery, `e8Z_thetaData`,
`hasMellin_P8reg_vendored`, `mellin_P8reg_eq_zero_iff_vendored`) is copied verbatim; the rest is new (`ThetaOnH` onwards).

## Straight note
These are classical identities (Jacobi, Dirichlet, `Θ_{E8} = E₄`). They put the zeros of `ζ`, shifted by `D/2 − 1`
(merging onto the critical line at `D = 2`), into the lattice absorption spectra. They do **not** by themselves constrain
where the zeros are: the functional equation is automatic from evenness and unimodularity, and the factorisation
`Z = (constant)·ζ(s)ζ(s−(D/2−1))` only says which zero set the lattice spectrum contains.
Tom's reading, recorded as his reading and not a theorem: the shift `(D−1)/2` matches the Myers–Perry rotation count
(D = 4 Kerr: 3/2; D = 8: 7/2).

## Rung D = 8 (`E₈`): everything closes (namespace `RH.Plans.DLadder`)
* **A1** `ThetaE8c τ = ∑_{v ∈ ℤ⁸} exp(π i τ vᵀE₈v)`; `differentiableOn_ThetaE8c` (holomorphic on `Im τ > 0`),
  `norm_ThetaE8c_le` / `ThetaH_bdd` (bounded at `i∞`).
* **A2** `ThetaE8c_add_one` (T-law, `Q` even), `ThetaE8c_S` (`Θ(−1/τ) = τ⁴Θ(τ)` on all of `ℍ`): from the imaginary-axis
  inversion `theta_E8_inversion` by the identity theorem (not via Jacobi forms: no branch of `√(−iτ)` needed).
  `thetaE8MF : ModularForm 𝒮ℒ 4` (via `slash_action_generators_SL2Z`).
* **A3** `thetaE8MF_eq_E4_vendored : thetaE8MF = E₄` (Mathlib's `levelOne_weight_four_rank_one`, constant `q`-coefficient 1).
* **A4** `hasSum_theta_q_vendored` (`Θ(τ) = ∑ r(m) qᵐ`), `rE8_eq_vendored : rE8 n = 240 * σ₃ n` for `n ≥ 1`
  (`rE8 n = #{v : vᵀE₈v = 2n}`).
* **A5** `LSeriesHasSum_sigma3_vendored` (`L(σ₃, s) = ζ(s)ζ(s−3)`, `Re s > 4`), `ZE8_eq_zeta_vendored :
  ZE8 s = 240 * 2^(-s) * (ζ s * ζ (s-3))` for `Re s > 4`; analytic continuation `ZE8cont_eq_Zfun_vendored`
  (`π^w Λ_{E8}(w)/Γ(w) = 240·2^{-w}ζ(w)ζ(w−3)` for `w ∉ {0,1,4}`, identity theorem on `ℂ ∖ {0,1,4}`);
  `Λ_E8_eq_zero_iff` and **`mellin_P8reg_eq_zero_iff_zeta_vendored`**: for `0 < Re s < 8`, `s ≠ 2`,
  `𝓜(P₈ − u^{-8})(s) = 0 ↔ ζ(s/2) = 0 ∨ ζ(s/2 − 3) = 0`.
  The exclusion `s = 2` (`w = 1`) is genuine, not a convenience: there the pole of `ζ(w)` cancels the trivial zero
  `ζ(−2) = 0`, so the Mathlib-literal disjunction would be true while `Λ_{E8}(1) ∝ ζ'(−2) ≠ 0`. Not proved here.

## Rungs D = 4 and D = 2: only the Jacobi side closes
* `hasSum_Zpow`: `∑_{y ∈ ℤⁿ} e^{-πt|y|²} = θ₃(t)ⁿ` (so `Θ_{ℤ⁴} = θ₃⁴`, `Θ_{ℤ²} = θ₃²`), and the inversions
  `Z4_inversion_vendored` (`t²`, weight 2), `Z2_inversion_vendored` (`t`, weight 1), `Zpow_inversion` (general `n`).
* **Not proved, with reasons.** (B) Jacobi's four-square count `r₄(n) = 8 ∑_{d | n, 4 ∤ d} d` (hence
  `Z_{ℤ⁴}(s) = 8(1 − 4^{1−s}) ζ(s) ζ(s−1)`): Mathlib has Lagrange's `Nat.sum_four_squares` (existence) and no `r₄`;
  the modular route needs `M₂(Γ₀(4))` (dimension 2, Eisenstein basis), and Mathlib has `Γ₀(N)` only as a subgroup
  (`CongruenceSubgroup.Gamma0`), Eisenstein series only for weight `≥ 3` and `Γ(N)`, and the level-one dimension
  formula only. Note for when it is proved: the factor `1 − 4^{1−w}` has zeros `w = 1 + πik/ln 2` on `Re w = 1`
  (the `k = 0` one cancelled by the pole of `ζ(w)`), so the `D = 4` absorption iff has a third alternative
  `4^{1−w} = 1` beside `ζ(w) = 0 ∨ ζ(w−1) = 0`.
  (C) `r₂(n) = 4 ∑_{d | n} χ₋₄(d)` (hence `Z_{ℤ²}(s) = 4 ζ(s) L(χ₋₄, s)`): `ZMod.χ₄` exists, as do `GaussianInt` and
  `Nat.Prime.sq_add_sq`, but no count of representations / norm-`n` Gaussian integers / `ζ_{ℚ(i)} = ζ·L(χ₄)`;
  an elementary proof by unique factorisation in `ℤ[i]` is a multi-hundred-line project, not attempted. The modular
  route is again `Γ₀(4)` with character. The Mellin/Epstein half (`Λ_{ℤⁿ}(w) = π^{-w}Γ(w) Z_{ℤⁿ}(w)`, strip form, `w ↔ n/2 − w`)
  is the `Generic` section below with the weight `4` replaced by `n/2`; it is not instantiated here.
-/

namespace RH.DLadder
open RH.E8Absorption

open Real MeasureTheory Filter Topology Asymptotics

set_option linter.unusedSectionVars false

section Strip

/-! ### Strip form of the weak FE-pair Mellin transform (copied verbatim from `BKTheta.lean`; pure Mathlib) -/






end Strip

section Products


end Products

section Theta1

open HurwitzZeta










end Theta1

section Lattice

open HurwitzZeta
























end Lattice

section Gram

open Matrix CartanMatrix







end Gram

section Generic

variable {ι : Type*} [Countable ι]



variable {q : ι → ℝ}























end Generic

section E8Data







end E8Data

section Main

open Matrix CartanMatrix


























end Main

section ThetaOnH

open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups






















lemma summable_theta_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun v : Fin 8 → ℤ => cexp (π * I * (Qi v : ℂ) * τ) :=
  Summable.of_norm (by simpa only [norm_theta_term] using summable_Qi hτ)




















































lemma Qh_eq_iff (v : Fin 8 → ℤ) (m : ℕ) : Qh v = m ↔ Qi v = 2 * (m : ℤ) := by
  have h1 := Qi_even v
  have h2 := Qi_nonneg v
  unfold Qh
  omega

lemma Qi_eq_zero {v : Fin 8 → ℤ} (h : Qi v = 0) : v = 0 := by
  by_contra hv
  have : 2 ≤ v ⬝ᵥ (E₈ *ᵥ v) := two_le_Qz ⟨v, hv⟩
  unfold Qi at h
  omega

lemma rE8_zero : rE8 0 = 1 := by
  unfold rE8
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, by simp [Qi]⟩⟩⟩
  have ha := Qi_eq_zero (by simpa using a.2)
  have hb := Qi_eq_zero (by simpa using b.2)
  rw [ha, hb]

/-- Grouping a summable family on `ℤ⁸` by the half-norm: `∑_v φ(Q(v)/2) = ∑_m r(m) φ(m)`. -/
lemma hasSum_fibre {a : ℂ} (φ : ℕ → ℂ) (h : HasSum (fun v : Fin 8 → ℤ => φ (Qh v)) a) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) * φ m) a := by
  have h2 := h.tsum_fiberwise Qh
  have key : ∀ m : ℕ, ∑' b : (Qh ⁻¹' {m}), φ (Qh b) = (rE8 m : ℂ) * φ m := fun m => by
    have e : ∑' b : (Qh ⁻¹' {m}), φ (Qh b) = ∑' _ : (Qh ⁻¹' {m}), φ m :=
      tsum_congr fun b => by rw [show Qh b = m from b.2]
    rw [e, tsum_const, nsmul_eq_mul]
    congr 2
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => Qh_eq_iff v m)
  simpa only [key] using h2

/-- **The q-expansion of `Θ_{E8}`**: for `τ ∈ ℍ`, `Θ(τ) = ∑_m r(m) qᵐ` with `q = e^{2πiτ}`. -/
theorem hasSum_theta_q_vendored (τ : UpperHalfPlane) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ m) (ThetaH τ) := by
  have hs := (summable_theta_term τ.im_pos).hasSum
  have e : (fun v : Fin 8 → ℤ => cexp (π * I * (Qi v : ℂ) * τ)) =
      fun v => (cexp (2 * π * I * τ)) ^ (Qh v) := by
    funext v
    rw [← Complex.exp_nat_mul]
    congr 1
    have h2 : (Qi v : ℂ) = 2 * (Qh v : ℂ) := by
      have := (Qh_eq_iff v (Qh v)).mp rfl
      exact_mod_cast this
    rw [h2]; ring
  have hs' : HasSum (fun v : Fin 8 → ℤ => (cexp (2 * π * I * τ)) ^ (Qh v)) (ThetaE8c τ) := by
    rw [← e]; exact hs
  have := hasSum_fibre (fun m => (cexp (2 * π * I * τ)) ^ m) hs'
  simpa [Function.Periodic.qParam, ThetaH, smul_eq_mul, nsmul_eq_mul] using this

open ModularForm EisensteinSeries UpperHalfPlane in
/-- **`Θ_{E8} = E₄`.** The lattice theta function of `E₈`, a weight-4 modular form for `SL₂(ℤ)`, equals the
normalised Eisenstein series `E₄` of Mathlib: the space `M₄(SL₂(ℤ))` is one-dimensional
(`levelOne_weight_four_rank_one`) and both have constant `q`-coefficient `1`. -/
theorem thetaE8MF_eq_E4_vendored : thetaE8MF = E₄ := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • (E₄ : ModularForm 𝒮ℒ 4) = thetaE8MF :=
    (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero _ ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) _
  have h0 : (rE8 0 : ℂ) = (qExpansion 1 (thetaE8MF : ℍ → ℂ)).coeff 0 :=
    ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaE8MF)
      (fun τ => hasSum_theta_q_vendored τ) 0
  have e : ((c • E₄ : ModularForm 𝒮ℒ 4) : ℍ → ℂ) = c • (E₄ : ℍ → ℂ) := rfl
  rw [← hc, e, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E₄,
    rE8_zero] at h0
  have h1 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp only [PowerSeries.coeff_smul, h1, smul_eq_mul, mul_one, Nat.cast_one] at h0
  rw [← hc, ← h0, one_smul]

open ModularForm EisensteinSeries UpperHalfPlane ArithmeticFunction in
/-- **`r(n) = 240 σ₃(n)`**: the number of vectors of `E₈` with `vᵀE₈v = 2n` is `240 · ∑_{d | n} d³` for `n ≥ 1`
(`240` roots at `n = 1`, `2160` vectors at `n = 2`). From `Θ_{E8} = E₄` and Mathlib's `q`-expansion of `E₄`. -/
theorem rE8_eq_vendored (n : ℕ) (hn : 1 ≤ n) : rE8 n = 240 * ArithmeticFunction.sigma 3 n := by
  have h : (rE8 n : ℂ) = (qExpansion 1 (E₄ : ℍ → ℂ)).coeff n := by
    have := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := thetaE8MF) (fun τ => hasSum_theta_q_vendored τ) n
    rw [thetaE8MF_eq_E4_vendored] at this
    exact this
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n, if_neg (by omega),
    show bernoulli 4 = -1 / 30 by decide +kernel] at h
  have h' : (rE8 n : ℂ) = 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast h'

end ThetaOnH

section LSeriesSigma3

open ArithmeticFunction Complex

/-- `L(n ↦ n³, s) = ζ(s − 3)` for `Re s > 4`. -/
theorem LSeries_cube_eq_riemannZeta {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n : ℕ => (n : ℂ) ^ 3) s = riemannZeta (s - 3) := by
  have hs1 : 1 < (s - 3).re := by rw [Complex.sub_re]; norm_num; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
    have : (n : ℂ) ^ (3 : ℂ) = (n : ℂ) ^ 3 := by exact_mod_cast Complex.cpow_natCast (n : ℂ) 3
    rw [this]
    have h3 : (n : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
    have h4 : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hn)
    field_simp

theorem LSeriesSummable_cube {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n : ℕ => (n : ℂ) ^ 3) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 4) hs ⟨1, fun n _ => ?_⟩
  simp [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`L(σ₃, s) = ζ(s) ζ(s − 3)` for `Re s > 4`**, as a `HasSum` over the terms `σ₃(n)/nˢ`. -/
theorem LSeriesHasSum_sigma3_vendored {s : ℂ} (hs : 4 < s.re) :
    LSeriesHasSum (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s
      (riemannZeta s * riemannZeta (s - 3)) := by
  have hs1 : 1 < s.re := by linarith
  have hz : LSeriesHasSum (fun n => (ArithmeticFunction.zeta n : ℂ)) s (riemannZeta s) :=
    LSeriesHasSum_zeta hs1
  have hc : LSeriesHasSum (fun n : ℕ => (n : ℂ) ^ 3) s (riemannZeta (s - 3)) := by
    have := (LSeriesSummable_cube hs).LSeriesHasSum
    rwa [LSeries_cube_eq_riemannZeta hs] at this
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ) ^ 3)
      = ⇑(↑(ArithmeticFunction.pow 3) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n : ℕ => (n : ℂ) ^ 3) = (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv]
  exact hz.convolution hc

end LSeriesSigma3

section EpsteinE8

open Matrix CartanMatrix Complex

lemma norm_epstein_term {s : ℂ} (x : ZNz) :
    ‖((Qz x : ℝ) : ℂ) ^ (-s)‖ = 1 / Qz x ^ s.re := by
  have hq : 0 < Qz x := by
    have := two_le_Qz x
    rw [Qz_eq_Qi]; unfold Qi
    exact_mod_cast (by omega : (0 : ℤ) < x.1 ⬝ᵥ (E₈ *ᵥ x.1))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re, Real.rpow_neg hq.le, one_div]

lemma hasSum_epstein_all {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s)) (ZE8 s) := by
  have hZ : Summable fun x : ZNz => ((Qz x : ℝ) : ℂ) ^ (-s) :=
    Summable.of_norm (by simpa only [norm_epstein_term] using summable_E8_epstein hs)
  have h1 : HasSum (fun x : ZNz => ((Qz x : ℝ) : ℂ) ^ (-s)) (ZE8 s) := hZ.hasSum
  have h2 := (hasSum_subtype_iff_indicator (f := fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s))
    (s := {v : Fin 8 → ℤ | v ≠ 0})).mp h1
  have e : {v : Fin 8 → ℤ | v ≠ 0}.indicator (fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s)) =
      fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s) := by
    funext v
    by_cases hv : v = 0
    · have hs0 : -s ≠ 0 := by
        intro h; have : s = 0 := neg_eq_zero.mp h
        rw [this] at hs; simp at hs; linarith
      simp [hv, Qi, Complex.zero_cpow hs0]
    · simp [Set.indicator, hv]
  rwa [e] at h2

/-- Grouping the Epstein series by the half-norm: `Z_{E8}(s) = ∑_m r(m) (2m)^{-s}`. -/
theorem hasSum_ZE8_fibre {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) (ZE8 s) := by
  have h := hasSum_epstein_all hs
  have e : (fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s)) =
      fun v => (fun m : ℕ => (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) (Qh v) := by
    funext v
    have := (Qh_eq_iff v (Qh v)).mp rfl
    simp only
    congr 2
    push_cast
    exact_mod_cast this
  rw [e] at h
  exact hasSum_fibre _ h

/-- **`Z_{E8}(s) = 240 · 2^{-s} · ζ(s) · ζ(s − 3)` for `Re s > 4`.** The Epstein zeta function
`Z_{E8}(s) = ∑_{v ≠ 0} (vᵀE₈v)^{-s}` of the lattice `E₈`, via `r(n) = 240 σ₃(n)` and `L(σ₃, s) = ζ(s)ζ(s−3)`. -/
theorem ZE8_eq_zeta_vendored {s : ℂ} (hs : 4 < s.re) :
    ZE8 s = 240 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3)) := by
  have h1 := hasSum_ZE8_fibre hs
  have h2 := (LSeriesHasSum_sigma3_vendored hs).mul_left (240 * (2 : ℂ) ^ (-s))
  have hs0 : -s ≠ 0 := by
    intro h; have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs; simp at hs; linarith
  have key : ∀ m : ℕ, (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s) =
      240 * (2 : ℂ) ^ (-s) * LSeries.term (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s m := by
    intro m
    rcases eq_or_ne m 0 with hm | hm
    · subst hm; simp [Complex.zero_cpow hs0, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hm, rE8_eq_vendored m (Nat.one_le_iff_ne_zero.mpr hm)]
      have e1 : (((2 * m : ℕ) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by push_cast; ring
      rw [e1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg m), Complex.cpow_neg ((m : ℝ) : ℂ)]
      push_cast
      field_simp
  have h3 : HasSum (fun m : ℕ => (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s))
      (240 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3))) := by
    have : (fun m : ℕ => (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) =
        fun i => 240 * (2 : ℂ) ^ (-s) *
          LSeries.term (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s i := funext key
    rw [this]; exact h2
  exact h1.unique h3

end EpsteinE8

section Continuation

open Complex







lemma ZE8cont_differentiableAt {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 4) : DifferentiableAt ℂ ZE8cont w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (h1.mul h2).mul (Λ_differentiableAt e8Z_thetaData h0 h4)

lemma Zfun_differentiableAt {w : ℂ} (h1 : w ≠ 1) (h4 : w ≠ 4) : DifferentiableAt ℂ Zfun w := by
  have a : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (-w)) w :=
    (differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)
  have b : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta h1
  have c : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - 3)) w := by
    have h : w - 3 ≠ 1 := fun h => h4 (by linear_combination h)
    exact (differentiableAt_riemannZeta h).comp w (differentiableAt_id.sub_const 3)
  exact ((differentiableAt_const _).mul a).mul (b.mul c)

lemma ZE8cont_eq_Zfun_of_re {w : ℂ} (hw : 4 < w.re) : ZE8cont w = Zfun w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZE8cont Zfun
  rw [Λ_E8_eq_epstein hw, ZE8_eq_zeta_vendored hw, Complex.cpow_neg]
  field_simp

/-- **Analytic continuation of the E8 Epstein zeta.** For `w ∉ {0, 1, 4}`,
`π^w Λ_{E8}(w) / Γ(w) = 240 · 2^{-w} · ζ(w) · ζ(w − 3)`: both sides are holomorphic on the connected open set
`ℂ ∖ {0, 1, 4}` and agree for `Re w > 4`. -/
theorem ZE8cont_eq_Zfun_vendored {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw4 : w ≠ 4) : ZE8cont w = Zfun w := by
  set S : Set ℂ := {0, 1, 4} with hS
  have hSf : S.Finite := Set.toFinite _
  have hUo : IsOpen Sᶜ := hSf.isClosed.isOpen_compl
  have hUc : IsPreconnected Sᶜ :=
    (hSf.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hf : AnalyticOnNhd ℂ ZE8cont Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4 := by simpa [hS] using hz
    exact (ZE8cont_differentiableAt hz'.1 hz'.2.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ Zfun Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4 := by simpa [hS] using hz
    exact (Zfun_differentiableAt hz'.2.1 hz'.2.2).differentiableWithinAt
  have h5 : (5 : ℂ) ∈ Sᶜ := by simp [hS]
  have hfreq : ∃ᶠ z in 𝓝[≠] (5 : ℂ), ZE8cont z = Zfun z := by
    refine Filter.Eventually.frequently ?_
    have : ∀ᶠ z in 𝓝 (5 : ℂ), 4 < z.re :=
      (continuous_re.tendsto 5).eventually (lt_mem_nhds (by norm_num : (4 : ℝ) < (5 : ℂ).re))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (this.mono fun z hz => ZE8cont_eq_Zfun_of_re hz)
  have := hf.eqOn_of_preconnected_of_frequently_eq hg hUc h5 hfreq
  exact this (show w ∈ Sᶜ by simp [hS, hw0, hw1, hw4])

/-- **The Λ_{E8} zero set in the strip is the zero set of `ζ(w) ζ(w − 3)`.** For `0 < Re w < 4`, `w ≠ 1`:
`Λ_{E8}(w) = 0 ↔ ζ(w) = 0 ∨ ζ(w − 3) = 0`. (At `w = 1` the pole of `ζ(w)` cancels the trivial zero `ζ(−2) = 0`
of `ζ(w − 3)`; `Λ_{E8}(1) ≠ 0` would need `ζ'(−2) ≠ 0`, not proved here.) -/
theorem Λ_E8_eq_zero_iff {w : ℂ} (h0 : 0 < w.re) (h4 : w.re < 4) (h1 : w ≠ 1) :
    E8FE.Λ w = 0 ↔ riemannZeta w = 0 ∨ riemannZeta (w - 3) = 0 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at h0
  have hw4 : w ≠ 4 := fun h => by rw [h] at h4; norm_num at h4
  have hE := ZE8cont_eq_Zfun_vendored hw0 h1 hw4
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  have h2 : (2 : ℂ) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
  unfold ZE8cont Zfun at hE
  constructor
  · intro h
    rw [h, mul_zero] at hE
    have : (240 : ℂ) * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3)) = 0 := hE.symm
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero (by norm_num) h2)
    · exact mul_eq_zero.mp h'
  · intro h
    have : (240 : ℂ) * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3)) = 0 := by
      rcases h with h | h <;> simp [h]
    rw [this] at hE
    have h3 : (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ ≠ 0 := mul_ne_zero hp (inv_ne_zero hG)
    exact (mul_eq_zero.mp hE).resolve_left h3

/-- **D = 8 absorption statement.** In the strip `0 < Re s < 8`, `s ≠ 2`, the regularised Mellin spectrum of the
E8 absorption state `P₈(u) − u^{-8}` vanishes exactly when `ζ(s/2) = 0` or `ζ(s/2 − 3) = 0`; with `w = s/2`
this is the two lines `Re w = 1/2` and `Re w = 7/2` (nontrivial zeros of `ζ(w)`, resp. of `ζ(w − 3)`) under RH. -/
theorem mellin_P8reg_eq_zero_iff_zeta_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2) :
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ riemannZeta (s / 2 - 3) = 0 := by
  rw [mellin_P8reg_eq_zero_iff_vendored h0 h1]
  refine Λ_E8_eq_zero_iff (by simpa using h0) (by simp; linarith) (fun h => h2 ?_)
  linear_combination 2 * h

end Continuation

section ZPowers

open HurwitzZeta

/-- **`Θ_{ℤⁿ} = θ₃ⁿ`** (the rungs `D = n`, `Q(y) = |y|²`): for `t > 0`,
`∑_{y ∈ ℤⁿ} e^{-π t |y|²} = θ₃(t)ⁿ`, `θ₃ = evenKernel 0`. -/
theorem hasSum_Zpow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun y : Fin n → ℤ => rexp (-π * (∑ i, ((y i : ℤ) : ℝ) ^ 2) * t)) (evenKernel 0 t ^ n) := by
  have h := hasSum_pi_prod n (fun k : ℤ => rexp (-π * (k : ℝ) ^ 2 * t)) (summ3 ht)
  rw [(hasSum_th3 ht).tsum_eq] at h
  refine h.congr_fun fun y => ?_
  rw [exp_sum_form (fun i => ((y i : ℤ) : ℝ) ^ 2) t]

/-- The Jacobi inversion for `ℤⁿ`: `θ₃(1/t)ⁿ = (√t)ⁿ θ₃(t)ⁿ`, i.e. weight `n/2`
(`n = 4`: `t²`; `n = 2`: `t`; `n = 8`: `t⁴`, the same weight as `E₈`). -/
theorem Zpow_inversion (n : ℕ) {t : ℝ} (ht : 0 < t) :
    evenKernel 0 (1 / t) ^ n = (t ^ (1 / 2 : ℝ)) ^ n * evenKernel 0 t ^ n := by
  have h3 := even_fe 0 ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  rw [h3, mul_pow]

/-- `D = 4`: `Θ_{ℤ⁴}(1/t) = t² Θ_{ℤ⁴}(t)`, weight 2. -/
theorem Z4_inversion_vendored {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 4 = t ^ 2 * evenKernel 0 t ^ 4 := by
  rw [Zpow_inversion 4 ht]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num

/-- `D = 2`: `Θ_{ℤ²}(1/t) = t Θ_{ℤ²}(t)`, weight 1. -/
theorem Z2_inversion_vendored {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 2 = t * evenKernel 0 t ^ 2 := by
  rw [Zpow_inversion 2 ht]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

end ZPowers

section E8Lines

/-! ## The critical line in E8 coordinates (Tom: "is the D 8 and then quasi at 1/8 7/8", "okay")

In the normalized variable `u = s/8` of the E8 absorption strip `0 < Re s < 8`, a zero `ρ` of `ζ` appears at `u = ρ/4` and at
`u = (ρ + 3)/4`. Under RH these are the two lines `Re u = 1/8` and `Re u = 7/8`.
* `e8_lines_of_rh_vendored`: RH ⇒ every zero of the E8 absorption spectrum in the strip (`s ≠ 2`) has `Re s = 1` or `Re s = 7`.
* `rh_strip_of_e8_lines_vendored`: conversely, if every such zero has `Re s ∈ {1, 7}`, then every zero of `ζ` in the critical strip
  `0 < Re ρ < 1` is on `Re ρ = ½`.
Straight: this is RH rescaled by the lattice, not a weaker statement; OpenAI's quasi-RH "no zeros with `Re s > 7/8`" for `ζ`
itself is a different (and unproved) statement that happens to share the number at `D = 8`. -/

open Complex

/-- **RH puts the E8 absorption spectrum on `Re(s/8) ∈ {1/8, 7/8}`.** -/
theorem e8_lines_of_rh_vendored (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2)
    (hz : mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0) : s.re = 1 ∨ s.re = 7 := by
  rcases (mellin_P8reg_eq_zero_iff_zeta_vendored h0 h1 h2).mp hz with h | h
  · left
    have hre := hRH (s / 2) h (by
        rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith) (by
        intro h1'
        rw [h1'] at h
        exact riemannZeta_one_ne_zero h)
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  · right
    have hre := hRH (s / 2 - 3) h (by
        rintro ⟨n, hn⟩
        have hr := congrArg Complex.re hn
        have hi := congrArg Complex.im hn
        simp at hr hi
        rcases n with _ | n
        · apply h2
          apply Complex.ext <;> simp <;> linarith
        · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hr
          linarith) (by
        intro h1'
        rw [h1'] at h
        exact riemannZeta_one_ne_zero h)
    have : (s / 2 - 3).re = s.re / 2 - 3 := by simp
    linarith

/-- **Conversely**, the E8 lines force every zero of `ζ` in the critical strip onto `Re ρ = ½`. -/
theorem rh_strip_of_e8_lines_vendored
    (hlines : ∀ s : ℂ, 0 < s.re → s.re < 8 → s ≠ 2 →
      mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 7)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.re = 1 / 2 := by
  have hs0 : 0 < (2 * ρ).re := by simp; linarith
  have hs1 : (2 * ρ).re < 8 := by simp; linarith
  have hs2 : 2 * ρ ≠ 2 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz : mellin (fun u => ((P8reg u : ℝ) : ℂ)) (2 * ρ) = 0 :=
    (mellin_P8reg_eq_zero_iff_zeta_vendored hs0 hs1 hs2).mpr (Or.inl (by simpa using hρ))
  rcases hlines _ hs0 hs1 hs2 hz with h | h <;> simp at h <;> linarith

end E8Lines

end RH.DLadder
