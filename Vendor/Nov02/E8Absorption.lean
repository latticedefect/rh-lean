-- VENDORED from intake/raw/plans_2026-11-02/e8_hodge/E8Absorption.lean@8931fbe1 (whole file; commit 8931fbe1, the E8 absorption spectrum; the one owner of the weight-generic theta/Mellin machinery): the module laid out at Gate A as Plans.Nov02.E8Absorption, minus the
-- declarations frozen in ['Def_RH_E8Absorption'], namespaces {'RH.Plans.WeilCS': 'RH.WeilCS', 'RH.Plans.E8Hodge': 'RH.E8Hodge', 'RH.Plans.HodgeRealisation': 'RH.HodgeRealisation', 'RH.Plans.NaturalHodge': 'RH.NaturalHodge', 'RH.Plans.E8Absorption': 'RH.E8Absorption', 'RH.Plans.DLadder': 'RH.DLadder', 'RH.Plans.CascadeBridge': 'RH.CascadeBridge', 'RH.Plans.Hum167': 'RH.Hum167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit29. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_E8Absorption

/-!
# The E8 absorption spectrum (2026-11-02)
Tom: "Hartnoll's absorption spectrum is BKTheta, this is pretty big, what about the E8 spec".

`BKTheta.lean` shows that the `ℤ`-periodized Berry–Keating ground state `P(u) = ∑_{n ≥ 1} ξ(n u)` has regularised Mellin
spectrum `∝ Λ(s)`, the completed Riemann zeta. Here the same construction is run for the lattice `E₈`: the
8-dimensional Gaussian ground state is periodized over `ℤ⁸` with the E8 quadratic form `Q(v) = vᵀ E₈ v`
(`E₈ = CartanMatrix.E₈`, even, unimodular, positive definite),

  `P₈(u) = ∑_{v ∈ ℤ⁸ ∖ 0} e^{-π u² Q(v)}`   (`P8`; the normalisation `2^{8/4} = 4` of `ξ₈` is a constant factor, omitted).

Mathlib only; pure trio (`propext`, `Classical.choice`, `Quot.sound`). No unproved steps, no native evaluation.
Intake file: nothing is imported from the repository (the strip-form lemmas of `BKTheta.lean` are copied).

## What is proved (namespace `RH.Plans.E8Absorption`)

**Step 2, the E8 theta functional equation (the engine).**
Mathlib has no multi-dimensional Poisson summation for a general lattice, so the route is the second one: the standard
coordinate model `E8 = {x ∈ ℤ⁸ ∪ (ℤ+½)⁸ : ∑ xᵢ ∈ 2ℤ}` (norm `|x|²`) is `D₈ ∪ (D₈ + (½,…,½))`, hence
`Θ_{E8} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)`, and the one-variable Jacobi inversions of Mathlib's `evenKernel` / `cosKernel`
(`θ₃(1/t) = √t θ₃(t)`, `θ₂(1/t) = √t θ₄(t)`, `θ₄(1/t) = √t θ₂(t)`) give the weight-4 law.
* `IsE8`, `nrm`, `Qe`, `gau`: the model in doubled coordinates `y = 2x ∈ ℤ⁸` (all `yᵢ` of one parity, `∑ yᵢ ≡ 0 mod 4`,
  norm `|y|²/4`).
* `hasSum_pi_prod`: `∑_{y ∈ ℤⁿ} ∏ g(yᵢ) = (∑ g)ⁿ` for absolutely summable `g`.
* `hasSum_th3`, `hasSum_th2`, `hasSum_th4`, `hasSum_th2_alt` (the half-shifted alternating sum vanishes),
  `even_fe`, `cos_fe`.
* `hasSum_E8ind`: for `t > 0`, `∑_{x ∈ E8} e^{-π t |x|²} = thetaE8 t = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)` (as a `HasSum` over `ℤ⁸`
  with the lattice indicator; the all-even and all-odd halves are summed separately).
* `thetaE8_inversion`: `thetaE8 (1/t) = t⁴ · thetaE8 t` for `t > 0`.
* **Gram equivalence** with `CartanMatrix.E₈`: `Φ : ℤ⁸ → ℤ⁸` (the Bourbaki simple-root basis in doubled coordinates, labelled
  to match Mathlib's Dynkin diagram), its integral inverse `Ψ`, `Φ_isE8`, `Ψ_Φ`, `Φ_Ψ`, and **`nrm_Φ : |Φ v|² = 4 · vᵀ E₈ v`**;
  `eZ : {v : ℤ⁸ // v ≠ 0} ≃ {y // IsE8 y ∧ y ≠ 0}` with `Qe_eZ`. So the model is exactly the lattice with Gram
  matrix `E₈`, and everything below is stated for `ℤ⁸` with `Q(v) = vᵀ E₈ v`.
* `Qz_even` (`Q(v)` is even), `two_le_Qz` (`Q(v) ≥ 2` for `v ≠ 0`), `e8_det` (`det E₈ = 1`, covolume `1`).
* `theta_E8_eq_jacobi`, **`theta_E8_inversion`**: `Θ(t) = 1 + ∑_{v≠0} e^{-π t Q(v)}` satisfies `Θ(1/t) = t⁴ Θ(t)`.

**Step 1, Mellin = Epstein (generic part, any lattice-like family `q` with `ThetaData q`).**
`ThetaData q` = norms `≥ 1`, theta series convergent for all `t > 0`, and `Θ(1/t) = t^4 Θ(t)`.
* `thetaFE : WeakFEPair ℂ` (`f = g = Θ`, `k = 4`, `ε = 1`, `f₀ = g₀ = 1`): Mathlib's abstract Mellin machinery applies.
* `summable_rpow`: `∑ q(x)^{-σ} < ∞` for `σ > 4`. **No lattice-point counting**: the sum of the Mellin integrals of
  finite sub-sums is bounded by the (finite) Mellin integral of the whole series, which converges by the functional equation.
* `hasSum_mellin_thetaFE`, `Λ_eq_epstein`: for `Re s > 4`, `Λ(s) = π^{-s} Γ(s) Z(s)`, `Z(s) = ∑ q(x)^{-s}`.

E8 instances: `e8Z_thetaData : ThetaData Qz`, `summable_E8_epstein` (`∑_{v≠0} Q(v)^{-σ} < ∞` for real `σ > 4`),
`hasSum_mellin_E8`, `Λ_E8_eq_epstein`, and in the `u`-variable
* **`hasMellin_P8_epstein_vendored`**: for `Re s > 8`, the Mellin integral of `P₈` converges and
  `𝓜P₈(s) = ½ π^{-s/2} Γ(s/2) ∑_{v ≠ 0} Q(v)^{-s/2}`  (the E8 Epstein zeta `Z_{E8}(s/2)`; `Γℝ(s) = π^{-s/2}Γ(s/2)`).

**Step 3, continuation and symmetry.**
* **`Λ8_functional`**: `Λ₈(8 − s) = Λ₈(s)` for all `s ∈ ℂ`, where `Λ₈(s) = ½ Λ_{E8}(s/2)` and `Λ_{E8} = E8FE.Λ` is the
  Mathlib continuation of the weak FE-pair (centre `Re s = 4`, i.e. `w ↔ 4 − w` for `w = s/2`: weight 4).
* **`hasMellin_P8reg_vendored`**: for `0 < Re s < 8`, the regularised state `P₈(u) − u^{-8}` (subtract the pole of `P₈` at `0`)
  has a convergent Mellin transform equal to `Λ₈(s)`; `mellin_P8reg_eq_zero_iff_vendored`: in the strip,
  `𝓜(P₈ − u^{-8})(s) = 0 ↔ Λ_{E8}(s/2) = 0`.
* `Λ8_differentiableAt` (holomorphic except at `s = 0, 8`), `Λ_E8_residue_four` (`(w−4)Λ(w) → 1`),
  `Λ_E8_residue_zero` (`wΛ(w) → −1`), `ZE8_eq_cont` / `epsteinCont` (`Z(w) = π^w Λ(w)/Γ(w)` is the meromorphic continuation).

## What this does and does not show (straight)

* **The E8 absorption spectrum exists and has the BKTheta shape**: a regularised Mellin transform, a symmetry
  `s ↔ 8 − s`, two simple poles, and (Step 1) it is the E8 Epstein zeta times the Gamma factor.
* **Not proved here**: the classical identification `Θ_{E8} = E₄` (the weight-4 Eisenstein series), which needs the
  dimension theory of modular forms. Through it, `Z_{E8}(s) = 240 · 2^{-s} · ζ(s) ζ(s − 3)`
  (first shells: 240 roots at `Q = 2`, `240 · σ₃(2) = 2160` vectors at `Q = 4`; not counted here: `E8Hodge.lean` has the
  240 by a kernel computation, `two_le_Qz` and `Qz_even` here give the shell structure `Q ∈ {2, 4, 6, …}` only).
  With that identification `Λ_{E8}` carries the zeros of `ζ` twice, as `ζ(w)` (critical line `Re w = ½`) and as `ζ(w − 3)`
  (`Re w = 7/2`), mirrored about the centre `w = 2` by the functional equation `w ↔ 4 − w`.
  That is a statement about a *different* object than BKTheta's `Λ_ℤ`: it does **not** by itself constrain the zeros of
  `ζ`. The functional equation proved here is automatic from the evenness and unimodularity of `E₈` (no arithmetic input),
  (`E₈` is the only even unimodular lattice of rank 8), and it says nothing about where the zeros lie.
* **Not here**: any Berry–Keating boundary condition or self-adjoint operator for `P₈`; the Hartnoll reading of the
  zeros as an absorption spectrum; a lattice-general Poisson summation (the proof is specific to `E₈ ⊃ D₈`).
* The normalisation `2^{8/4} = 4` of `ξ₈` (so the literal periodized `ξ₈` is `4 · P₈`) is not carried.
-/

namespace RH.E8Absorption

open Real MeasureTheory Filter Topology Asymptotics

set_option linter.unusedSectionVars false

section Strip

/-! ### Strip form of the weak FE-pair Mellin transform (copied verbatim from `BKTheta.lean`; pure Mathlib) -/

/-- Mellin transform of `x ↦ x^{-k}` on `[1, ∞)`: `1/(k − s)` for `Re s < k`. -/
theorem hasMellin_rpow_neg_Ici {k : ℝ} {s : ℂ} (hs : s.re < k) :
    HasMellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s
      (1 / ((k : ℂ) - s)) := by
  have hs' : 0 < (-s).re + (k : ℂ).re := by simp; linarith
  have hG := hasMellin_cpow_Ioc (k : ℂ) hs'
  have hF : (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ)) =
      fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) (t ^ (-1 : ℝ)) := by
    funext t
    rw [Real.rpow_neg_one]
    by_cases ht : 1 ≤ t
    · have ht0 : 0 < t := by linarith
      have h1 : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ ht⟩
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht), Set.indicator_of_mem h1,
        ← Complex.ofReal_cpow (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
    · have h1 : t⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        rintro ⟨h2, h3⟩
        have : 0 < t := inv_pos.mp h2
        have := (inv_le_one₀ this).mp h3
        exact ht this
      rw [Set.indicator_of_notMem (by simpa using ht), Set.indicator_of_notMem h1]
  refine ⟨?_, ?_⟩
  · rw [hF, MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    have e : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
    rw [e]; exact hG.1
  · have : mellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s =
        mellin (fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) t⁻¹) s := by
      rw [hF]; simp_rw [Real.rpow_neg_one]
    rw [this, mellin_comp_inv, hG.2]
    congr 1; ring

/-- The correction term separating `f_modif` from `f − f₀ − ε x^{-k} g₀`:
`ε g₀ x^{-k}` on `[1, ∞)` and `f₀` on `(0, 1]`. -/
noncomputable def corr (P : WeakFEPair ℂ) (x : ℝ) : ℂ :=
  (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => (P.ε * P.g₀) * ((x ^ (-P.k) : ℝ) : ℂ)) x +
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => P.f₀) x

/-- Mellin transform of the correction term: `ε g₀/(k − s) + f₀/s` for `0 < Re s < k`. -/
theorem hasMellin_corr (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (corr P) s ((P.ε * P.g₀) * (1 / ((P.k : ℂ) - s)) + P.f₀ * (1 / s)) := by
  have hF := hasMellin_rpow_neg_Ici hk
  have hI := hasMellin_one_Ioc h0
  have e : corr P = fun x => (P.ε * P.g₀) * (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-P.k) : ℝ) : ℂ)) x +
      P.f₀ * (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x := by
    funext x
    simp only [corr, Set.indicator_apply]
    split_ifs <;> simp
  rw [e]
  have h1 := hasMellin_const_smul hF.1 (P.ε * P.g₀)
  have h2 := hasMellin_const_smul hI.1 P.f₀
  have h3 := hasMellin_add h1.1 h2.1
  simp only [smul_eq_mul] at h1 h2 h3
  refine ⟨h3.1, ?_⟩
  rw [h3.2, h1.2, h2.2, hF.2, hI.2]

/-- `f_modif` is `f − f₀ − ε x^{-k} g₀` plus the correction, off the single point `x = 1`. -/
theorem f_modif_eq (P : WeakFEPair ℂ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    P.f_modif x = (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) + corr P x := by
  rcases lt_or_gt_of_ne hx1 with h | h
  · have h1 : x ∉ Set.Ici (1 : ℝ) := by simpa using h
    have h2 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h.le⟩
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_notMem (by simpa using h.le), Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx, h⟩),
      Set.indicator_of_notMem h1, Set.indicator_of_mem h2, smul_eq_mul]
    ring
  · have h1 : x ∈ Set.Ici (1 : ℝ) := h.le
    have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := by simpa using fun _ => h
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), Set.indicator_of_notMem (Set.notMem_Ioo_of_ge h.le),
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    ring

/-- **Strip form of the weak FE-pair Mellin transform.** For `0 < Re s < k` the transform of
`f − f₀ − ε x^{-k} g₀` (subtract BOTH constant terms) converges and equals `Λ(s)`. -/
theorem hasMellin_strip (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s (P.Λ s) := by
  have hm : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hc := hasMellin_corr P h0 hk
  have hsub := hasMellin_sub hm hc.1
  have hae : (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x => P.f_modif x - corr P x := by
    have hne : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) :=
        compl_mem_ae_iff.mpr (Set.subsingleton_singleton.measure_zero _)
      exact this.mono fun x hx _ => hx
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
    rw [f_modif_eq P hx0 hx1]; ring
  have hae2 : (fun x : ℝ => (x : ℂ) ^ (s - 1) •
        (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ => (x : ℂ) ^ (s - 1) • (P.f_modif x - corr P x) :=
    hae.mono fun x hx => congrArg _ hx
  refine ⟨?_, ?_⟩
  · exact (hsub.1.congr hae2.symm)
  · have e1 : mellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s =
        mellin (fun x => P.f_modif x - corr P x) s := integral_congr_ae hae2
    rw [e1, hsub.2, hc.2]
    show P.Λ₀ s - _ = P.Λ s
    simp only [WeakFEPair.Λ, smul_eq_mul]
    ring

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
















lemma integrableOn_term {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * rexp (-(r * t))) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := r) (by linarith)
    one_pos hr
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [neg_mul]

/-- The Mellin integrand of the nonzero theta series is integrable for real `σ > 4` (from the weak FE-pair). -/
lemma integrableOn_G (hd : ThetaData q) {σ : ℝ} (hσ : 4 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * thetaP q t) (Set.Ioi 0) := by
  have hmc : MellinConvergent (fun t : ℝ => (thetaFE hd).f t - (thetaFE hd).f₀) (σ : ℂ) :=
    ((thetaFE hd).hasMellin (s := (σ : ℂ)) (by simpa [thetaFE] using hσ)).1
  have h2 : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((σ : ℂ) - 1) • ((thetaFE hd).f t - (thetaFE hd).f₀)‖)
      (Set.Ioi 0) := hmc.norm
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  have h1 : ((thetaFE hd).f t - (thetaFE hd).f₀) = ((thetaP q t : ℝ) : ℂ) := by
    simp [thetaFE]
  simp only [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaP_nonneg t)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp

/-- **Summability of the Epstein series**, for real `σ > 4`: `∑ₓ q(x)^{-σ} < ∞`. No lattice-point counting: it
follows from the Mellin convergence given by the functional equation. -/
lemma summable_rpow (hd : ThetaData q) {σ : ℝ} (hσ : 4 < σ) : Summable fun x => 1 / q x ^ σ := by
  have hσ0 : 0 < σ := by linarith
  have hq : ∀ x, 0 < q x := fun x => by linarith [hd.one_le x]
  have hf : Summable fun x => (1 / (π * q x)) ^ σ * Real.Gamma σ := by
    refine summable_of_sum_le (c := ∫ t in Set.Ioi 0, t ^ (σ - 1) * thetaP q t)
      (fun x => by have := hq x; positivity) (fun u => ?_)
    have hpq : ∀ x, 0 < π * q x := fun x => mul_pos Real.pi_pos (hq x)
    have e1 : ∀ x ∈ u, (1 / (π * q x)) ^ σ * Real.Gamma σ =
        ∫ t in Set.Ioi 0, t ^ (σ - 1) * rexp (-(π * q x * t)) := by
      intro x _
      rw [integral_rpow_mul_exp_neg_mul_Ioi hσ0 (hpq x)]
    rw [Finset.sum_congr rfl e1, ← integral_finsetSum _ (fun x _ => integrableOn_term (hpq x) hσ0)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun x _ => integrableOn_term (hpq x) hσ0))
      (integrableOn_G hd hσ) measurableSet_Ioi (fun t ht => ?_)
    have ht' : 0 < t := ht
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht'.le _)
    unfold thetaP
    refine ((hd.summable t ht').sum_le_tsum u (fun x _ => (Real.exp_pos _).le)).trans' ?_
    refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
    congr 1; ring
  have hc : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have := hf.mul_left (π ^ σ / Real.Gamma σ)
  refine this.congr (fun x => ?_)
  have hx := hq x
  rw [one_div, Real.inv_rpow (mul_pos Real.pi_pos hx).le, Real.mul_rpow Real.pi_pos.le hx.le]
  have : 0 < π ^ σ := Real.rpow_pos_of_pos Real.pi_pos σ
  have : 0 < q x ^ σ := Real.rpow_pos_of_pos hx σ
  field_simp




/-- **Step 1, termwise Mellin identity.** For `Re s > 4`, the Mellin transform of the nonzero theta series, which is
`Λ(s)` of the weak FE-pair, is the termwise sum `∑ₓ π^{-s} Γ(s) q(x)^{-s}`. -/
theorem hasSum_mellin_thetaFE (hd : ThetaData q) {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun x => (π : ℂ) ^ (-s) * Complex.Gamma s * 1 / ((q x : ℝ) : ℂ) ^ s) ((thetaFE hd).Λ s) := by
  have hs0 : 0 < s.re := by linarith
  have hk : (thetaFE hd).k < s.re := by simpa [thetaFE] using hs
  have hM := (thetaFE hd).hasMellin hk
  have hF : (fun t : ℝ => (thetaFE hd).f t - (thetaFE hd).f₀) = fun t => ((thetaP q t : ℝ) : ℂ) := by
    funext t; simp [thetaFE]
  rw [hF] at hM
  have hq : ∀ x, (1 : ℂ) = 0 ∨ 0 < q x := fun x => Or.inr (by linarith [hd.one_le x])
  have := hasSum_mellin_pi_mul (a := fun _ => (1 : ℂ)) (q := q) (F := fun t => ((thetaP q t : ℝ) : ℂ))
    (s := s) hq hs0 (fun t ht => ?_) ?_
  · rw [← hM.2]; exact this
  · have h := ((hd.summable t ht).hasSum)
    have h2 := Complex.hasSum_ofReal.mpr h
    simpa [thetaP] using h2
  · simpa using (summable_rpow hd hs)

/-- **Step 1.** For `Re s > 4`: `Λ(s) = π^{-s} Γ(s) Z(s)`, with `Z` the Epstein zeta function. -/
theorem Λ_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 4 < s.re) :
    (thetaFE hd).Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * epstein q s := by
  rw [← (hasSum_mellin_thetaFE hd hs).tsum_eq, epstein, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Complex.cpow_neg, Complex.cpow_neg (((q x : ℝ) : ℂ)), mul_one, div_eq_mul_inv]

/-- Mellin transforms only see the values on `(0, ∞)`. -/
lemma mellin_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) (s : ℂ) :
    mellin f s = mellin g s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [h t ht]

/-- Convergence of a Mellin transform only depends on the values on `(0, ∞)`. -/
lemma mellinConvergent_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) {s : ℂ}
    (hf : MellinConvergent f s) : MellinConvergent g s :=
  hf.congr_fun (fun t ht => by simp only [h t ht]) measurableSet_Ioi

/-- Substituting `t = u²` halves the Mellin variable: `𝓜(F ∘ (·²))(s) = ½ 𝓜F(s/2)`. -/
lemma hasMellin_comp_sq {F G : ℝ → ℂ} {s L : ℂ} (h : HasMellin F (s / 2) L)
    (hG : ∀ u : ℝ, 0 < u → G u = F (u ^ (2 : ℝ))) : HasMellin G s ((1 / 2 : ℂ) * L) := by
  have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
  have hC : MellinConvergent (fun u : ℝ => F (u ^ (2 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0), e]; exact h.1
  refine ⟨mellinConvergent_congr_pos (fun u hu => (hG u hu).symm) hC, ?_⟩
  rw [mellin_congr_pos hG, mellin_comp_rpow, e, h.2]
  simp







/-- **Mellin transform of `P`, region of convergence.** For `Re s > 8`, `𝓜P(s) = ½ Λ(s/2)`. -/
theorem hasMellin_periodized (hd : ThetaData q) {s : ℂ} (hs : 8 < s.re) :
    HasMellin (fun u => ((periodized q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hk : (thetaFE hd).k < (s / 2).re := by simp [thetaFE]; linarith
  have hM := (thetaFE hd).hasMellin hk
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  simp [thetaFE, periodized]

/-- **Step 1 in the `u`-variable.** For `Re s > 8`: `𝓜P(s) = ½ π^{-s/2} Γ(s/2) Z(s/2)`, `Z` the Epstein zeta. -/
theorem mellin_periodized_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 8 < s.re) :
    mellin (fun u => ((periodized q u : ℝ) : ℂ)) s =
      (1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * epstein q (s / 2)) := by
  rw [(hasMellin_periodized hd hs).2, Λ_eq_epstein hd (by simp; linarith)]

/-- **Strip form.** For `0 < Re s < 8`, the regularised ground state `P(u) − u^{-8}` has a convergent Mellin
transform, equal to `½ Λ(s/2)`, the analytic continuation of the Epstein–Mellin expression. -/
theorem hasMellin_periodizedReg (hd : ThetaData q) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    HasMellin (fun u => ((periodizedReg q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hs0 : 0 < (s / 2).re := by simpa using h0
  have hs1 : (s / 2).re < (thetaFE hd).k := by simp [thetaFE]; linarith
  have hM := hasMellin_strip (thetaFE hd) hs0 hs1
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  have h8 : (u ^ (2 : ℝ)) ^ (-(4 : ℝ)) = (u ^ 8)⁻¹ := by
    rw [← Real.rpow_mul hu.le, show (2 : ℝ) * -4 = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
      Real.rpow_natCast]
  simp [thetaFE, periodizedReg, periodized]
  ring

/-- **Functional equation of the weak FE-pair**: `Λ(4 − w) = Λ(w)`. -/
theorem Λ_functional (hd : ThetaData q) (w : ℂ) : (thetaFE hd).Λ (4 - w) = (thetaFE hd).Λ w := by
  have h := (thetaFE hd).functional_equation w
  have hs : (thetaFE hd).symm.Λ w = (thetaFE hd).Λ w := by
    simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, thetaFE]
  rw [hs] at h
  have hk : ((thetaFE hd).k : ℂ) = 4 := by simp [thetaFE]
  have he : (thetaFE hd).ε = 1 := rfl
  rw [hk, he, one_smul] at h
  exact h

/-- `Λ` is holomorphic away from its two simple poles `w = 0` and `w = 4`. -/
theorem Λ_differentiableAt (hd : ThetaData q) {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 4) :
    DifferentiableAt ℂ (thetaFE hd).Λ w :=
  (thetaFE hd).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [thetaFE] using h4))

/-- The cut-off (pole-free) transform `Λ₀ = 𝓜(f_modif)` is entire. -/
theorem Λ₀_differentiable (hd : ThetaData q) : Differentiable ℂ (thetaFE hd).Λ₀ :=
  (thetaFE hd).differentiable_Λ₀

/-- Residue of `Λ` at `w = 4`: `(w − 4) Λ(w) → 1`. -/
theorem Λ_residue_four (hd : ThetaData q) :
    Tendsto (fun w : ℂ => (w - 4) * (thetaFE hd).Λ w) (𝓝[≠] 4) (𝓝 1) := by
  have h := (thetaFE hd).Λ_residue_k
  simpa [thetaFE] using h

/-- Residue of `Λ` at `w = 0`: `w Λ(w) → −1`. -/
theorem Λ_residue_zero (hd : ThetaData q) :
    Tendsto (fun w : ℂ => w * (thetaFE hd).Λ w) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h := (thetaFE hd).Λ_residue_zero
  simpa [thetaFE] using h

/-- The meromorphic continuation of the Epstein zeta function, `Z(w) = π^w Λ(w)/Γ(w)`. -/
noncomputable def epsteinCont (hd : ThetaData q) (w : ℂ) : ℂ :=
  (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * (thetaFE hd).Λ w

/-- The continuation agrees with the Epstein series for `Re w > 4`. -/
theorem epstein_eq_cont (hd : ThetaData q) {w : ℂ} (hw : 4 < w.re) : epstein q w = epsteinCont hd w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  rw [epsteinCont, Λ_eq_epstein hd hw, Complex.cpow_neg]
  field_simp

/-- The continued Epstein zeta function is holomorphic away from `w = 0, 4`. -/
theorem epsteinCont_differentiableAt (hd : ThetaData q) {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 4) :
    DifferentiableAt ℂ (epsteinCont hd) w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (h1.mul h2).mul (Λ_differentiableAt hd h0 h4)




end Generic

section E8Data



















end E8Data

section Main

open Matrix CartanMatrix




























/-- **Unimodularity** (covolume `1`): `det E₈ = 1`, Mathlib's `CartanMatrix.E₈_det`. -/
theorem e8_det : E₈.det = 1 := CartanMatrix.E₈_det













/-- `P₈(u) = ∑_{v ≠ 0} e^{-π u² Q(v)}`. -/
theorem P8_eq (u : ℝ) : P8 u = ∑' v : ZNz, rexp (-π * Qz v * u ^ 2) := rfl







/-- **Step 1 (convergence).** `∑_{v ≠ 0} Q(v)^{-σ}` converges for real `σ > 4`, i.e. the Epstein zeta
`Z_{E8}(s/2)` for `Re s > 8`. -/
theorem summable_E8_epstein {σ : ℝ} (hσ : 4 < σ) : Summable fun v : ZNz => 1 / Qz v ^ σ :=
  summable_rpow e8Z_thetaData hσ

/-- **Step 1 (termwise Mellin identity).** For `Re s > 4`, `∑_{v ≠ 0} π^{-s} Γ(s) Q(v)^{-s}` converges to `Λ(s)`. -/
theorem hasSum_mellin_E8 {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun v : ZNz => (π : ℂ) ^ (-s) * Complex.Gamma s * 1 / ((Qz v : ℝ) : ℂ) ^ s) (E8FE.Λ s) :=
  hasSum_mellin_thetaFE e8Z_thetaData hs

/-- **Step 1.** `Λ_{E8}(s) = π^{-s} Γ(s) Z_{E8}(s)` for `Re s > 4`. -/
theorem Λ_E8_eq_epstein {s : ℂ} (hs : 4 < s.re) :
    E8FE.Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * ZE8 s :=
  Λ_eq_epstein e8Z_thetaData hs

/-- **Step 1, in the `u`-variable.** For `Re s > 8`: the Mellin transform of the E8 absorption state is
`𝓜P₈(s) = ½ π^{-s/2} Γ(s/2) ∑_{v ≠ 0} Q(v)^{-s/2}`; the integral converges. -/
theorem hasMellin_P8_epstein_vendored {s : ℂ} (hs : 8 < s.re) :
    HasMellin (fun u => ((P8 u : ℝ) : ℂ)) s
      ((1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * ZE8 (s / 2))) := by
  have h := hasMellin_periodized e8Z_thetaData hs
  rwa [Λ_eq_epstein e8Z_thetaData (by simp; linarith)] at h




/-- **Step 3, symmetry.** `Λ₈(8 − s) = Λ₈(s)`: the Mellin spectrum of the absorption state is symmetric about
`Re s = 4`, i.e. `Λ_{E8}(4 − w) = Λ_{E8}(w)` for `w = s/2` (weight `4`: `k ↔ 4 − k`). -/
theorem Λ8_functional (s : ℂ) : Λ8 (8 - s) = Λ8 s := by
  unfold Λ8
  have : (8 - s) / 2 = 4 - s / 2 := by ring
  rw [this]
  exact congrArg _ (Λ_functional e8Z_thetaData (s / 2))

/-- **Step 3, strip form.** For `0 < Re s < 8` the regularised state `P₈(u) − u^{-8}` has a convergent Mellin
transform equal to `Λ₈(s)`, the analytic continuation of the Epstein–Mellin expression across the critical strip. -/
theorem hasMellin_P8reg_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    HasMellin (fun u => ((P8reg u : ℝ) : ℂ)) s (Λ8 s) :=
  hasMellin_periodizedReg e8Z_thetaData h0 h1

/-- **Step 3, absorption statement.** In the strip, the regularised Mellin spectrum of `P₈` vanishes exactly where
the continued Epstein–theta transform `Λ_{E8}(s/2)` does. -/
theorem mellin_P8reg_eq_zero_iff_vendored {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 ↔ E8FE.Λ (s / 2) = 0 := by
  rw [(hasMellin_P8reg_vendored h0 h1).2, Λ8]
  simp

/-- **Entire modulo poles.** `Λ₈` is holomorphic except for simple poles at `s = 0` and `s = 8`. -/
theorem Λ8_differentiableAt {s : ℂ} (h0 : s ≠ 0) (h8 : s ≠ 8) : DifferentiableAt ℂ Λ8 s := by
  have h : DifferentiableAt ℂ (fun s : ℂ => E8FE.Λ (s / 2)) s := by
    have hd : DifferentiableAt ℂ E8FE.Λ (s / 2) :=
      Λ_differentiableAt e8Z_thetaData (by simpa using h0) (by
        intro h; apply h8; linear_combination 2 * h)
    have hs2 : DifferentiableAt ℂ (fun s : ℂ => s / 2) s := differentiableAt_id.div_const (2 : ℂ)
    exact hd.comp s hs2
  exact h.const_mul _

/-- The pole at `w = 4` (`s = 8`) of the E8 completed zeta has residue `1`. -/
theorem Λ_E8_residue_four : Tendsto (fun w : ℂ => (w - 4) * E8FE.Λ w) (𝓝[≠] 4) (𝓝 1) :=
  Λ_residue_four e8Z_thetaData

/-- The pole at `w = 0` has residue `−1`. -/
theorem Λ_E8_residue_zero : Tendsto (fun w : ℂ => w * E8FE.Λ w) (𝓝[≠] 0) (𝓝 (-1)) :=
  Λ_residue_zero e8Z_thetaData

/-- **Meromorphic continuation of `Z_{E8}`**: `Z(w) = π^w Λ(w)/Γ(w)` for `Re w > 4`, holomorphic away from `0, 4`. -/
theorem ZE8_eq_cont {w : ℂ} (hw : 4 < w.re) : ZE8 w = epsteinCont e8Z_thetaData w :=
  epstein_eq_cont e8Z_thetaData hw

end Main

end RH.E8Absorption
