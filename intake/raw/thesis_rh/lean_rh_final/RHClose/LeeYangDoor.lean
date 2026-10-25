/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.LeeYangBridge

/-!
# RHClose.LeeYangDoor — the Lee–Yang door with the Wick phase in the right place

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on (all read whole, 2026-09-03):**
- `RiemannHypothesis/LeeYangBridge.lean`: `Xi_line`, `Xi_line_differentiable`, `Xi_line_ne_zero`,
  `affine_inverse`, `affine_inverse_im`, `approximant_zeros_real`, `isingZ_diag_differentiable`,
  and the proof of `rh_of_leeYangRepresentation` (mirrored below line for line).
- `ClassicalRH/LeeYang/NSpinFull.lean`: `isingZ` (the multivariate partition function,
  `Σ_S (∏_{i∈S} z i) · exp(−2β Σ_{i∈S} Σ_{j∉S} J i j)`) and `ruelle_core` (multivariate Lee–Yang:
  `isingZ n J β z ≠ 0` whenever every `‖z k‖ < 1`, for `β > 0`, `J ≥ 0` symmetric).
- `ClassicalRH/LeeYang/Brandt167.lean`: `isingZ_diag`, `isingZ_diag_eq_sum`, `isingWeight`,
  `isingWeight_compl`, `isingZ_diag_self_inversive` (its complement-reindexing proof is the
  template for `isingZ_inv` below, without the conjugation).
- `RiemannHypothesis/HurwitzZeros.lean`: `im_eq_zero_of_limit` (Hurwitz, pure trio).
- Mathlib: `Finset.prod_sdiff`, `Finset.prod_inv_distrib`, `Complex.norm_exp`,
  `Real.exp_lt_one`, `Complex.exp_ne_zero`, `Complex.exp_sum`.

## Why this file exists (ledger 2026-09-03rr §A–B)

`LeeYangBridge.LeeYangRepresentation` asks `c k * isingZ_diag(e^{i s t})` to converge to
`Xi_line`. By `isingZ_diag_self_inversive`, on `‖z‖ = 1` one has `isingZ_diag z = z^n ·
conj(isingZ_diag z)`, so `e^{-i s n t/2} · isingZ_diag(e^{i s t})` is REAL for real `t`: every
typed approximant is a rotating phase `e^{i s n t/2}` times a real function, while `Xi_line` is real
and non-constant on the real axis. The phase has to be in the approximant. Two corrected doors:

* **Centered diagonal door** (`centeredApproximant`): `c · e^{-i s n t/2} · isingZ_diag(e^{i s t})`.
  Same zeros as the typed approximant (the phase never vanishes), so `approximant_zeros_real`
  transfers verbatim.
* **Weighted door** (`weightedApproximant`): sites `i` with weights `ω i > 0`, fugacities
  `e^{i s ω_i t}`, phase `e^{-i s Ω t/2}` with `Ω = Σ ω i`. This is where the primon gas lives
  (`ω p = log p`, `ẑ_p = p^{½-s}`): for `Im t > 0` every fugacity has norm `< 1` (ruelle_core
  applies); for `Im t < 0` every fugacity has norm `> 1`, and the inversion identity
  `isingZ z = (∏ z_i) · isingZ z⁻¹` (complement reindexing, `isingWeight_compl`) reduces to the
  first case. So every zero has real `t`; Hurwitz closes exactly as in `LeeYangBridge`.

The phase lemmas below feed the completed obstruction proof in
`RHClose/TypedDoorUnsatisfiable.lean`. That downstream module exports both
`RHClose.TypedDoor.typed_door_unsatisfiable` and the compatibility name
`RHClose.LeeYangDoor.typed_door_unsatisfiable`; import it to use either theorem.
-/

namespace RHClose.LeeYangDoor

open Complex ClassicalRH.LeeYang.NSpinFull ClassicalRH.LeeYang.Proof
  ClassicalRH.LeeYang.Brandt167 RiemannHypothesis.LeeYangBridge

noncomputable section

/-! ## The inversion identity for the multivariate partition function -/

/-- **Inversion identity.** For real symmetric `J` and nowhere-vanishing fugacities,
`isingZ n J β z = (∏ i, z i) · isingZ n J β (fun i => (z i)⁻¹)`. Proof: reindex the sum over
`S` by the complement `univ \ S`, use `isingWeight_compl` (the weight is complement-symmetric),
and `∏_{i ∈ univ \ S} z i = (∏ i, z i) · ∏_{i ∈ S} (z i)⁻¹` (`Finset.prod_sdiff`,
`Finset.prod_inv_distrib`). Template: the proof of `isingZ_diag_self_inversive`, minus `conj`. -/
theorem isingZ_inv (n : ℕ) (J : Fin n → Fin n → ℝ) (hJsymm : ∀ i j, J i j = J j i) (β : ℝ)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    isingZ n J β z = (∏ i, z i) * isingZ n J β (fun i => (z i)⁻¹) := by
  have key : ∀ S : Finset (Fin n),
      (∏ i, z i) * (∏ i ∈ S, (z i)⁻¹) = ∏ i ∈ Finset.univ \ S, z i := by
    intro S
    rw [Finset.prod_inv_distrib]
    have hSne : (∏ i ∈ S, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)
    have hsplit : (∏ i, z i) = (∏ i ∈ S, z i) * ∏ i ∈ Finset.univ \ S, z i := by
      rw [← Finset.compl_eq_univ_sdiff]
      exact (Finset.prod_mul_prod_compl S z).symm
    rw [hsplit, mul_comm (∏ i ∈ S, z i) (∏ i ∈ Finset.univ \ S, z i), mul_assoc,
      mul_inv_cancel₀ hSne, mul_one]
  unfold isingZ
  rw [Finset.mul_sum]
  have hstep1 : (Finset.univ : Finset (Finset (Fin n))).sum
      (fun S => (∏ i, z i) *
        ((S.prod fun i => (z i)⁻¹) *
          (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) : ℂ)))
      = (Finset.univ : Finset (Finset (Fin n))).sum
      (fun S => (∏ i ∈ Finset.univ \ S, z i) *
        (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) : ℂ)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, key S]
  rw [hstep1]
  have hreindex : (Finset.univ : Finset (Finset (Fin n))).sum
      (fun S => (∏ i ∈ Finset.univ \ S, z i) *
        (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) : ℂ))
    = (Finset.univ : Finset (Finset (Fin n))).sum
      (fun T => (∏ i ∈ T, z i) *
        (↑(Real.exp (-2 * β *
            ((Finset.univ \ T).sum fun i => (Finset.univ \ (Finset.univ \ T)).sum fun j => J i j)))
          : ℂ)) := by
    apply Finset.sum_nbij' (fun S => Finset.univ \ S) (fun T => Finset.univ \ T)
    · intro S _; exact Finset.mem_univ _
    · intro T _; exact Finset.mem_univ _
    · intro S _; ext x; simp
    · intro T _; ext x; simp
    · intro S _
      have hSS : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
      rw [hSS]
  rw [hreindex]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 2
  have hwc := ClassicalRH.LeeYang.Brandt167.isingWeight_compl n J hJsymm β T
  unfold ClassicalRH.LeeYang.Brandt167.isingWeight at hwc
  exact hwc.symm

/-- The multivariate partition function is nonvanishing when every fugacity has norm `> 1`
(from `ruelle_core` through `isingZ_inv`). -/
theorem isingZ_ne_zero_of_norm_gt_one (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖) :
    isingZ n J β z ≠ 0 := by
  have hzne : ∀ i, z i ≠ 0 := fun i => norm_pos_iff.mp (zero_lt_one.trans (hz i))
  rw [isingZ_inv n J hJsymm β z hzne]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hzne i)) ?_
  refine ruelle_core n J β hβ hJnn hJsymm (fun i => (z i)⁻¹) fun i => ?_
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (hz i)

/-! ## The weighted door -/

/-- Weighted fugacities `e^{i s ω_i t}`. -/
def weightedFugacity {n : ℕ} (s : ℝ) (ω : Fin n → ℝ) (t : ℂ) : Fin n → ℂ :=
  fun i => Complex.exp (I * (s : ℂ) * (ω i : ℂ) * t)

/-- The centered weighted approximant
`c · e^{-i s Ω t/2} · isingZ n J β (e^{i s ω_i t})`, `Ω = Σ ω i`. -/
def weightedApproximant (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (ω : Fin n → ℝ) (c : ℂ)
    (t : ℂ) : ℂ :=
  c * Complex.exp (-(I * (s : ℂ) * ((∑ i, ω i : ℝ) : ℂ) * t) / 2) *
    isingZ n J β (weightedFugacity s ω t)

/-- `‖e^{i s ω t}‖ = exp(-(s ω) · Im t)`. -/
theorem norm_weightedFugacity {n : ℕ} (s : ℝ) (ω : Fin n → ℝ) (t : ℂ) (i : Fin n) :
    ‖weightedFugacity s ω t i‖ = Real.exp (-(s * ω i * t.im)) := by
  unfold weightedFugacity
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Every zero of a weighted approximant has real parameter.** `Im t > 0`: all fugacity norms
`< 1`, `ruelle_core`. `Im t < 0`: all norms `> 1`, `isingZ_ne_zero_of_norm_gt_one`. -/
theorem weightedApproximant_zeros_real (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ)
    (ω : Fin n → ℝ) (c : ℂ) (hβ : 0 < β) (hs : 0 < s) (hω : ∀ i, 0 < ω i)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i) (hc : c ≠ 0) :
    ∀ t : ℂ, weightedApproximant n J β s ω c t = 0 → t.im = 0 := by
  intro t ht
  unfold weightedApproximant at ht
  have hz0 : isingZ n J β (weightedFugacity s ω t) = 0 := by
    rcases mul_eq_zero.mp ht with h1 | h2
    · exact absurd h1 (mul_ne_zero hc (Complex.exp_ne_zero _))
    · exact h2
  rcases lt_trichotomy t.im 0 with him | him | him
  · exfalso
    have hgt : ∀ i, 1 < ‖weightedFugacity s ω t i‖ := by
      intro i
      rw [norm_weightedFugacity]
      apply Real.one_lt_exp_iff.mpr
      have h1 : 0 < s * ω i := mul_pos hs (hω i)
      nlinarith
    exact isingZ_ne_zero_of_norm_gt_one n J β hβ hJnn hJsymm (weightedFugacity s ω t) hgt hz0
  · exact him
  · exfalso
    have hlt : ∀ i, ‖weightedFugacity s ω t i‖ < 1 := by
      intro i
      rw [norm_weightedFugacity]
      apply Real.exp_lt_one_iff.mpr
      have h1 : 0 < s * ω i := mul_pos hs (hω i)
      nlinarith
    exact absurd hz0 (ruelle_core n J β hβ hJnn hJsymm (weightedFugacity s ω t) hlt)

/-- The weighted approximant is entire: `isingZ` is a finite sum of `(∏_{i∈S} e^{i s ω_i t}) ·
(real constant)`, and `∏_{i∈S} e^{i s ω_i t} = e^{i s (Σ_{i∈S} ω_i) t}` (`Complex.exp_sum`). -/
theorem weightedApproximant_differentiable (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ)
    (ω : Fin n → ℝ) (c : ℂ) :
    Differentiable ℂ (weightedApproximant n J β s ω c) := by
  have hZ : Differentiable ℂ (fun t : ℂ => isingZ n J β (weightedFugacity s ω t)) := by
    have heq : (fun t : ℂ => isingZ n J β (weightedFugacity s ω t))
        = fun t => (Finset.univ : Finset (Finset (Fin n))).sum
            (fun S => Complex.exp (I * (s : ℂ) * ((∑ i ∈ S, ω i : ℝ) : ℂ) * t) *
              (↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) :
                ℂ)) := by
      funext t
      unfold isingZ weightedFugacity
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      rw [← Complex.exp_sum]
      congr 1
      have hstep : (I * (s : ℂ) * t) * (S.sum fun i => (ω i : ℂ))
          = S.sum fun i => I * (s : ℂ) * (ω i : ℂ) * t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [← hstep]
      push_cast
      ring
    rw [heq]
    refine Differentiable.fun_sum fun S _ => ?_
    exact (Complex.differentiable_exp.comp
      ((differentiable_const (I * (s : ℂ) * ((∑ i ∈ S, ω i : ℝ) : ℂ))).mul
        differentiable_id)).mul_const _
  have hphase : Differentiable ℂ
      (fun t : ℂ => Complex.exp (-(I * (s : ℂ) * ((∑ i, ω i : ℝ) : ℂ) * t) / 2)) :=
    Complex.differentiable_exp.comp
      ((((differentiable_const (I * (s : ℂ) * ((∑ i, ω i : ℝ) : ℂ))).mul
        differentiable_id).neg).div_const 2)
  unfold weightedApproximant
  exact ((differentiable_const c).mul hphase).mul hZ

/-- **The weighted Lee–Yang representation of `Ξ`** (the door in the primon coordinates). -/
def LeeYangRepresentationWeighted : Prop :=
  ∃ (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (s : ℕ → ℝ)
    (ω : ∀ k, Fin (n k) → ℝ) (c : ℕ → ℂ),
    (∀ k, 0 < β k) ∧ (∀ k, 0 < s k) ∧ (∀ k i, 0 < ω k i) ∧
    (∀ k i j, 0 ≤ J k i j) ∧ (∀ k i j, J k i j = J k j i) ∧ (∀ k, c k ≠ 0) ∧
    TendstoLocallyUniformly
      (fun k t => weightedApproximant (n k) (J k) (β k) (s k) (ω k) (c k) t)
      Xi_line Filter.atTop

/-- **The weighted door.** Mirror of `LeeYangBridge.rh_of_leeYangRepresentation` with
`weightedApproximant_differentiable` / `weightedApproximant_zeros_real` in place of
`approximant_differentiable` / `approximant_zeros_real`. -/
theorem rh_of_leeYangRepresentationWeighted (hrep : LeeYangRepresentationWeighted) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨n, J, β, s, ω, c, hβ, hs, hω, hJnn, hJsymm, hcne, hconv⟩ := hrep
  have hfdiff : ∀ k, Differentiable ℂ (weightedApproximant (n k) (J k) (β k) (s k) (ω k) (c k)) :=
    fun k => weightedApproximant_differentiable (n k) (J k) (β k) (s k) (ω k) (c k)
  have hreal : ∀ᶠ k in Filter.atTop,
      ∀ z : ℂ, weightedApproximant (n k) (J k) (β k) (s k) (ω k) (c k) z = 0 → z.im = 0 :=
    Filter.Eventually.of_forall fun k =>
      weightedApproximant_zeros_real (n k) (J k) (β k) (s k) (ω k) (c k) (hβ k) (hs k) (hω k)
        (hJnn k) (hJsymm k) (hcne k)
  intro ρ hρ
  obtain ⟨hζ, hre0, hre1⟩ := hρ
  have hξ : RiemannHypothesis.Xi.xi ρ = 0 :=
    (RiemannHypothesis.Xi.xi_zero_iff ρ).mpr ⟨hζ, hre0, hre1⟩
  have hXiline : Xi_line (-I * (ρ - 1 / 2)) = 0 := by
    unfold Xi_line
    rw [affine_inverse]
    exact hξ
  have htim := RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit hfdiff Xi_line_differentiable
    hreal hconv Xi_line_ne_zero hXiline
  rw [affine_inverse_im] at htim
  linarith

/-! ## The centered diagonal door (ω ≡ 1) -/

/-- The centered diagonal approximant `c · e^{-i s n t/2} · isingZ_diag(e^{i s t})`. -/
def centeredApproximant (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ) (t : ℂ) : ℂ :=
  c * Complex.exp (-(I * (s : ℂ) * (n : ℂ) * t) / 2) *
    isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t))

/-- Same zeros as the typed approximant: the phase never vanishes, then
`LeeYangBridge.approximant_zeros_real`. -/
theorem centeredApproximant_zeros_real (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ)
    (hβ : 0 < β) (hs : 0 < s) (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (hc : c ≠ 0) :
    ∀ t : ℂ, centeredApproximant n J β s c t = 0 → t.im = 0 := by
  intro t ht
  unfold centeredApproximant at ht
  have hexp_ne : Complex.exp (-(I * (s : ℂ) * (n : ℂ) * t) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hswap : (c * isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t))) *
      Complex.exp (-(I * (s : ℂ) * (n : ℂ) * t) / 2) = 0 := by
    have hcomm : (c * isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t))) *
        Complex.exp (-(I * (s : ℂ) * (n : ℂ) * t) / 2)
      = c * Complex.exp (-(I * (s : ℂ) * (n : ℂ) * t) / 2) *
        isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t)) := by ring
    rw [hcomm]; exact ht
  have hcz : c * isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t)) = 0 :=
    (mul_eq_zero.mp hswap).resolve_right hexp_ne
  exact approximant_zeros_real n J β s c hβ hs hJnn hJsymm hc t hcz

/-- Entire: phase times `LeeYangBridge.approximant_differentiable`'s function. -/
theorem centeredApproximant_differentiable (n : ℕ) (J : Fin n → Fin n → ℝ) (β s : ℝ) (c : ℂ) :
    Differentiable ℂ (centeredApproximant n J β s c) := by
  have hexp : Differentiable ℂ (fun t : ℂ => Complex.exp (I * (s : ℂ) * t)) :=
    Complex.differentiable_exp.comp ((differentiable_const (I * (s : ℂ))).mul differentiable_id)
  have hZ :
      Differentiable ℂ (fun t : ℂ => isingZ n J β (fun _ => Complex.exp (I * (s : ℂ) * t))) :=
    (isingZ_diag_differentiable n J β).comp hexp
  have hphase : Differentiable ℂ (fun t : ℂ => Complex.exp (-(I * (s : ℂ) * (n : ℂ) * t) / 2)) :=
    Complex.differentiable_exp.comp
      (((differentiable_const (I * (s : ℂ) * (n : ℂ))).mul differentiable_id).neg.div_const 2)
  unfold centeredApproximant
  exact ((differentiable_const c).mul hphase).mul hZ

/-- **The centered Lee–Yang representation of `Ξ`** (Newman's condition on Pólya's Φ, with the
Wick phase in the approximant). -/
def LeeYangRepresentationCentered : Prop :=
  ∃ (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (s : ℕ → ℝ) (c : ℕ → ℂ),
    (∀ k, 0 < β k) ∧ (∀ k, 0 < s k) ∧ (∀ k i j, 0 ≤ J k i j) ∧ (∀ k i j, J k i j = J k j i) ∧
    (∀ k, c k ≠ 0) ∧
    TendstoLocallyUniformly
      (fun k t => centeredApproximant (n k) (J k) (β k) (s k) (c k) t) Xi_line Filter.atTop

/-- **The centered door.** Mirror of `rh_of_leeYangRepresentation`. -/
theorem rh_of_leeYangRepresentationCentered (hrep : LeeYangRepresentationCentered) :
    RiemannHypothesis.RiemannHypothesis := by
  obtain ⟨n, J, β, s, c, hβ, hs, hJnn, hJsymm, hcne, hconv⟩ := hrep
  have hfdiff : ∀ k, Differentiable ℂ (centeredApproximant (n k) (J k) (β k) (s k) (c k)) :=
    fun k => centeredApproximant_differentiable (n k) (J k) (β k) (s k) (c k)
  have hreal : ∀ᶠ k in Filter.atTop,
      ∀ z : ℂ, centeredApproximant (n k) (J k) (β k) (s k) (c k) z = 0 → z.im = 0 :=
    Filter.Eventually.of_forall fun k =>
      centeredApproximant_zeros_real (n k) (J k) (β k) (s k) (c k) (hβ k) (hs k) (hJnn k)
        (hJsymm k) (hcne k)
  intro ρ hρ
  obtain ⟨hζ, hre0, hre1⟩ := hρ
  have hξ : RiemannHypothesis.Xi.xi ρ = 0 :=
    (RiemannHypothesis.Xi.xi_zero_iff ρ).mpr ⟨hζ, hre0, hre1⟩
  have hXiline : Xi_line (-I * (ρ - 1 / 2)) = 0 := by
    unfold Xi_line
    rw [affine_inverse]
    exact hξ
  have htim := RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit hfdiff Xi_line_differentiable
    hreal hconv Xi_line_ne_zero hXiline
  rw [affine_inverse_im] at htim
  linarith

/-! ## The phase obstruction in the typed door (ledger rr §A) -/

/-- On the unit circle, `isingZ_diag z = z^n · conj(isingZ_diag z)`
(`isingZ_diag_self_inversive` with `1 / conj z = z`). -/
theorem isingZ_diag_circle_conj (n : ℕ) (J : Fin n → Fin n → ℝ) (hJsymm : ∀ i j, J i j = J j i)
    (β : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    isingZ_diag n J β z = z ^ n * conj (isingZ_diag n J β z) := by
  have hzne : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact one_ne_zero hz.symm
  have hmul : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hcz_ne : conj z ≠ 0 := by
    intro h; rw [h, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hconjinv : 1 / conj z = z := by
    rw [div_eq_iff hcz_ne]; exact hmul.symm
  have hsi := isingZ_diag_self_inversive n J hJsymm β z hzne
  rwa [hconjinv] at hsi

/-- For real `t`, `e^{-i s n t/2} · isingZ_diag(e^{i s t})` is real: the typed approximant is a
rotating phase `e^{i s n t/2}` times a real function of `t`. -/
theorem typedApproximant_phase_real (n : ℕ) (J : Fin n → Fin n → ℝ)
    (hJsymm : ∀ i j, J i j = J j i) (β s : ℝ) (t : ℝ) :
    (Complex.exp (-(I * (s : ℂ) * (n : ℂ) * (t : ℂ)) / 2) *
      isingZ_diag n J β (Complex.exp (I * (s : ℂ) * (t : ℂ)))).im = 0 := by
  set z : ℂ := Complex.exp (I * (s : ℂ) * (t : ℂ)) with hzdef
  set w : ℂ := Complex.exp (-(I * (s : ℂ) * (n : ℂ) * (t : ℂ)) / 2) with hwdef
  have hznorm : ‖z‖ = 1 := by
    rw [hzdef]
    have he : I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [he]
    exact Complex.norm_exp_ofReal_mul_I (s * t)
  have hZeq := isingZ_diag_circle_conj n J hJsymm β z hznorm
  have hconjw : conj w = w * z ^ n := by
    have h1 : conj w = Complex.exp (conj (-(I * (s : ℂ) * (n : ℂ) * (t : ℂ)) / 2)) := by
      rw [hwdef]; exact (Complex.exp_conj _).symm
    have h2 : conj (-(I * (s : ℂ) * (n : ℂ) * (t : ℂ)) / 2)
        = -(I * (s : ℂ) * (n : ℂ) * (t : ℂ)) / 2 + (n : ℂ) * (I * (s : ℂ) * (t : ℂ)) := by
      simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
        map_ofNat]
      ring
    rw [h1, h2, Complex.exp_add, Complex.exp_nat_mul, ← hwdef, ← hzdef]
  apply Complex.conj_eq_iff_im.mp
  simp only [map_mul, hconjw, mul_assoc, ← hZeq]

/- The typed door's impossibility is proved in `RHClose/TypedDoorUnsatisfiable.lean`, using
`typedApproximant_phase_real` above. Its compatibility alias in this namespace is declared
there as well, preserving the import direction and avoiding a circular dependency. -/

end

end RHClose.LeeYangDoor
