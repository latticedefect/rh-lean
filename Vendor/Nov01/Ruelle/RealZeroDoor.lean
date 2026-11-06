-- VENDORED from intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and real-zero approximant doors): the module laid out at Gate A as Plans.Nov01.Ruelle.RealZeroDoor, minus the
-- declarations frozen in ['Def_RH_LeeYangDoors_RealZeroDoor'], namespaces {'ClassicalRH.LeeYang': 'RH.Ruelle', 'ClassicalRH.BrandtData': 'RH.Ruelle.BrandtData', 'RHClose.PrimonFerromagnet': 'RH.Ruelle.PrimonFerromagnet'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit35. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Hub
import Definitions.Def_RH_LeeYangPrimes_Sites
import Theorems.Thm_RH_Hub_hub
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Theorems.Thm_RH_LeeYangPrimes_site
import Theorems.Thm_RH_LeeYangPrimes_prod_sites
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core
import Theorems.Thm_RH_Ruelle_Proof_zeros_on_unit_circle

/-!
# RealZeroDoor — the sealed Hurwitz door in the "real-zero" (Lee–Yang / Pólya / de Bruijn) coordinate

One sealed theorem is the common sink of every real-root approach to RH:
`RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` (Hurwitz: a locally-uniform limit of zero-free analytic functions is
zero-free or ≡ 0).  Apply it after the affine change of variable `t = -i (s - 1/2)`, which carries the open half-plane
`Re s > 1/2` onto the lower half-plane `Im t < 0`, and carries ξ to `Ξ(t) = ξ(1/2 + i t)` (`xiLine`).  Then:

  *entire `F k` with only real zeros, `F k → Ξ` locally uniformly on ℂ   ⟹   RH.*      (`rh_of_realRooted_approximants`)

Three faces of the same door are instantiated below:
* Lee–Yang (thesis `LeeYangBridge.rh_of_leeYangRepresentation`, whose typed hypothesis `LeeYangRepresentation` is refuted by
  thesis `TypedDoorUnsatisfiable`, see CONNECTIONS.md): here the
  Lee–Yang property of the approximant is an explicit hypothesis (`hLY`: no zero in the open unit disc) together with
  self-inversivity (`hSI`), and the circle theorem `zeros_on_circle_vendored` (copied-in-spirit from `Proof.zeros_on_unit_circle`)
  is proved; the sealed `RH.LeeYangPrimes.site/prod_sites` then give a genuine instance (`siteProd_*`).
* Laguerre–Pólya (real-rooted polynomials).
* de Bruijn–Newman (thesis `RealRootedClosed.rh_of_zero_mem`, `DeBruijnStrip.rh_of_lambda_nonpos''`): a family `H t` of
  real-rooted entire functions with `H t → c·Ξ`.

HONESTY.  Since RH makes the constant sequence `F k = Ξ` admissible, `rh_iff_realRooted_approximants_vendored` shows the door is
*equivalent* to RH; the content lives in constructing the `F k` (and in `hconv`), none of which is proved here.
-/

namespace RH.ConnectLeeYang

open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-! ## ξ facts needed (copied from the thesis `Xi.lean`, as in `XiHub.lean`) -/

theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2).mul
    differentiable_completedZeta₀).add_const _

@[simp] theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

theorem xi_zero_iff (ρ : ℂ) : xi ρ = 0 ↔ RH.Thesis.IsNontrivialZero ρ := by
  unfold RH.Thesis.IsNontrivialZero
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · constructor
    · intro h
      rw [xi_zero] at h
      norm_num at h
    · rintro ⟨-, h, -⟩
      simp at h
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · constructor
    · intro h
      rw [xi_one] at h
      norm_num at h
    · rintro ⟨-, -, h⟩
      simp at h
  · rw [xi_eq_completed hρ0 hρ1]
    have hne : (ρ * (ρ - 1) / 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | hcz
      · exact absurd h1 hne
      · have hζ : riemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0, hcz, zero_div]
        refine ⟨hζ, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have hcz' : completedRiemannZeta (1 - ρ) = 0 :=
            (completedRiemannZeta_one_sub ρ).trans hcz
          have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
          have hζ' : riemannZeta (1 - ρ) = 0 := by
            rw [riemannZeta_def_of_ne_zero h1ρ_ne, hcz', zero_div]
          have hre : (1 : ℝ) ≤ (1 - ρ).re := by
            rw [Complex.sub_re, Complex.one_re]
            linarith
          exact riemannZeta_ne_zero_of_one_le_re hre hζ'
        · by_contra hge
          push_neg at hge
          exact riemannZeta_ne_zero_of_one_le_re hge hζ
    · rintro ⟨hζ, hre0, hre1⟩
      have hGne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
      have hdef := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hdef
      have hcz : completedRiemannZeta ρ = 0 :=
        (div_eq_zero_iff.mp hdef.symm).resolve_right hGne
      rw [mul_eq_zero]
      right
      exact hcz

theorem xi_two_ne_zero : xi 2 ≠ 0 := by
  rw [Ne, xi_zero_iff]
  rintro ⟨-, -, h⟩
  norm_num at h

theorem xi_eq_zero_of_zeta_zero {s : ℂ} (hs : 1 / 2 < s.re) (hz : riemannZeta s = 0) : xi s = 0 := by
  rw [xi_zero_iff]
  refine ⟨hz, by linarith, ?_⟩
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hz

/-! ## The coordinate change -/







theorem toT_continuous : Continuous toT := by unfold toT; fun_prop

theorem affine_inverse_vendored (ρ : ℂ) : (1 : ℂ) / 2 + toT ρ * I = ρ := by
  unfold toT
  have h : (-I * (ρ - 1 / 2)) * I = -(I * I) * (ρ - 1 / 2) := by ring
  rw [h, Complex.I_mul_I]; ring

theorem toT_im (ρ : ℂ) : (toT ρ).im = 1 / 2 - ρ.re := by
  simp [toT, Complex.mul_im, Complex.sub_im, Complex.sub_re]

theorem xiLine_toT (s : ℂ) : xiLine (toT s) = xi s := by
  unfold xiLine; rw [affine_inverse_vendored]

/-! ## The core: real-zero approximants of Ξ force RH (through the sealed Hurwitz door) -/

/-- **The real-zero door.**  Entire `F k` whose zeros are all real and which converge locally uniformly on ℂ to
`Ξ(t) = ξ(1/2 + i t)` force Mathlib's RH.  Proof: `G k s = F k (toT s)` is zero-free analytic on `Re s > 1/2`
(a zero would have `Im (toT s) = 1/2 - Re s ≠ 0`), `G k → ξ` locally uniformly, and the sealed
`riemannHypothesis_of_zeroFree_limit` is applied with `L := ξ`; `hL`, `hL2`, `hLζ` hold for ξ. -/
theorem rh_of_realRooted_approximants (F : ℕ → ℂ → ℂ) (hF : ∀ k, Differentiable ℂ (F k))
    (hreal : ∀ k z, F k z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly F xiLine atTop) :
    _root_.RiemannHypothesis := by
  have hG : TendstoLocallyUniformly (fun k => F k ∘ toT) (xiLine ∘ toT) atTop :=
    hconv.comp toT toT_continuous
  have hxi : (xiLine ∘ toT) = xi := funext xiLine_toT
  rw [hxi] at hG
  refine RH.Hurwitz.riemannHypothesis_of_zeroFree_limit xi
    (fun s _ => xi_differentiable.analyticAt s) xi_two_ne_zero
    (fun s hs _ hz => xi_eq_zero_of_zeta_zero hs hz) (fun k => F k ∘ toT)
    (fun k => ((hF k).comp (by unfold toT; fun_prop : Differentiable ℂ toT)).differentiableOn)
    ?_ (hG.tendstoLocallyUniformlyOn)
  intro k s hs h0
  have := hreal k _ h0
  rw [toT_im] at this
  linarith

/-- The door is exactly RH: conversely RH makes `F k = Ξ` admissible.  (A restatement, not a reduction.) -/
theorem rh_iff_realRooted_approximants_vendored :
    _root_.RiemannHypothesis ↔
      ∃ F : ℕ → ℂ → ℂ, (∀ k, Differentiable ℂ (F k)) ∧ (∀ k z, F k z = 0 → z.im = 0) ∧
        TendstoLocallyUniformly F xiLine atTop := by
  constructor
  · intro h
    refine ⟨fun _ => xiLine, fun _ => ?_, ?_, ?_⟩
    · exact (xi_differentiable.comp
        ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))))
    · intro k z hz
      have hleaf := (RH.Hub.leaf_iff_thesisRH).1 ((RH.Hub.leaf_iff_mathlibRH).2 h)
      have hnt : RH.Thesis.IsNontrivialZero (1 / 2 + z * I) := (xi_zero_iff _).1 hz
      have := hleaf _ hnt
      have hre : ((1 : ℂ) / 2 + z * I).re = 1 / 2 - z.im := by simp [Complex.mul_re]; ring
      linarith
    · intro u hu x
      exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun n y _ => refl_mem_uniformity hu⟩
  · rintro ⟨F, hF, hreal, hconv⟩
    exact rh_of_realRooted_approximants F hF hreal hconv

/-! ## Face 1: Lee–Yang (circle theorem shape) -/

/-- Self-inversive exclusion: no zero in the open unit disc, zeros reflected under `z ↦ 1/conj z`, ⟹ every zero
lies on `|z| = 1`.  (Same mathematics as thesis `ClassicalRH/LeeYang/Proof.lean :: zeros_on_unit_circle`.) -/
theorem zeros_on_circle_vendored {P : ℂ → ℂ}
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0)
    (hSI : ∀ z : ℂ, z ≠ 0 → P z = 0 → P ((starRingEnd ℂ z)⁻¹) = 0)
    {z : ℂ} (hz : P z = 0) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hLY 0 (by simp) hz
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact absurd hz (hLY z h)
  · exact h
  · exfalso
    have hw : ‖(starRingEnd ℂ z)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ h
    exact hLY _ hw (hSI z hz0 hz)

/-- **Lee–Yang parametrisation `z = e^{i σ t}`, `σ > 0`**: zeros of `c · P(e^{iσt})` are real. -/
theorem realZeros_of_leeYang_vendored {P : ℂ → ℂ} {c : ℂ} {σ : ℝ} (hσ : 0 < σ) (hc : c ≠ 0)
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0)
    (hSI : ∀ z : ℂ, z ≠ 0 → P z = 0 → P ((starRingEnd ℂ z)⁻¹) = 0)
    (t : ℂ) (ht : c * P (Complex.exp (I * (σ : ℂ) * t)) = 0) : t.im = 0 := by
  have hz : P (Complex.exp (I * (σ : ℂ) * t)) = 0 := (mul_eq_zero.mp ht).resolve_left hc
  have h1 := zeros_on_circle_vendored hLY hSI hz
  have hnorm : ‖Complex.exp (I * (σ : ℂ) * t)‖ = Real.exp (-(σ * t.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hnorm] at h1
  have h2 : -(σ * t.im) = 0 := (Real.exp_eq_one_iff _).mp h1
  have h3 : σ * t.im = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left hσ.ne'

/-- **Lee–Yang representation of Ξ ⟹ RH** (the thesis's `rh_of_leeYangRepresentation`, with `ruelle_core` replaced by the
hypothesis `hLY` (the thesis proves it for ferromagnetic Ising in `NSpinFull.ruelle_core`); the sealed Hurwitz door replaces the thesis's `HurwitzZeros.im_eq_zero_of_limit`). -/
theorem rh_of_leeYang_approximants_vendored (P : ℕ → ℂ → ℂ) (hPd : ∀ k, Differentiable ℂ (P k))
    (c : ℕ → ℂ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (hc : ∀ k, c k ≠ 0)
    (hLY : ∀ k z, ‖z‖ < 1 → P k z ≠ 0)
    (hSI : ∀ k z, z ≠ 0 → P k z = 0 → P k ((starRingEnd ℂ z)⁻¹) = 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k * P k (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine rh_of_realRooted_approximants _ (fun k => ?_) (fun k t ht => ?_) hconv
  · have hexp : Differentiable ℂ (fun t : ℂ => Complex.exp (I * (σ k : ℂ) * t)) :=
      Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
    exact ((hPd k).comp hexp).const_mul (c k)
  · exact realZeros_of_leeYang_vendored (hσ k) (hc k) (hLY k) (hSI k) t ht

/-! ### A genuine instance: the sealed uncoupled sites `1 - c z + z²` -/




theorem siteProd_differentiable_vendored {ι : Type*} (F : Finset ι) (c : ι → ℝ) :
    Differentiable ℂ (siteProd F c) := by
  unfold siteProd
  exact Differentiable.fun_finsetProd fun i _ => by fun_prop

/-- sealed `RH.LeeYangPrimes.prod_sites`, diagonal. -/
theorem siteProd_LY_vendored {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ F, c i ^ 2 ≤ 4)
    (z : ℂ) (hz : ‖z‖ < 1) : siteProd F c z ≠ 0 :=
  RH.LeeYangPrimes.prod_sites F c hc (fun _ => z) (fun _ => hz)

/-- the quadratic site is self-inversive: real coefficients and palindromic. -/
theorem siteProd_SI_vendored {ι : Type*} (F : Finset ι) (c : ι → ℝ) (z : ℂ) (hz0 : z ≠ 0)
    (h : siteProd F c z = 0) : siteProd F c ((starRingEnd ℂ z)⁻¹) = 0 := by
  unfold siteProd at h ⊢
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp h
  refine Finset.prod_eq_zero hi ?_
  have hcz : starRingEnd ℂ z ≠ 0 := by simpa using hz0
  have h' := congrArg (starRingEnd ℂ) hzi
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, Complex.conj_ofReal] at h'
  field_simp
  linear_combination h'

/-- Zeros of `∏ (1 - c_i e^{iσt} + e^{2iσt})` are real (for `|c_i| ≤ 2`): the finite, uncoupled Lee–Yang
approximants are real-rooted, (this is the sealed `prod_sites` + the circle exclusion). -/
theorem siteProd_realZeros_vendored {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ F, c i ^ 2 ≤ 4) {σ : ℝ} (hσ : 0 < σ) (t : ℂ)
    (ht : siteProd F c (Complex.exp (I * (σ : ℂ) * t)) = 0) : t.im = 0 := by
  have := realZeros_of_leeYang_vendored (P := siteProd F c) (c := 1) hσ one_ne_zero
    (siteProd_LY_vendored F c hc) (siteProd_SI_vendored F c) t (by simpa using ht)
  exact this

/-- **Sealed-instance door**: finite uncoupled Lee–Yang products converging to Ξ force RH. -/
theorem rh_of_siteProd_approximants_vendored (F : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ k, ∀ i ∈ F k, c k i ^ 2 ≤ 4) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ)
    (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => C k * siteProd (F k) (c k) (Complex.exp (I * (σ k : ℂ) * t))) xiLine atTop) :
    _root_.RiemannHypothesis :=
  rh_of_leeYang_approximants_vendored (fun k => siteProd (F k) (c k)) (fun k => siteProd_differentiable_vendored _ _) C σ hσ hC
    (fun k z hz => siteProd_LY_vendored (F k) (c k) (hc k) z hz)
    (fun k z hz0 h => siteProd_SI_vendored (F k) (c k) z hz0 h) hconv

/-! ## Face 2: Laguerre–Pólya (real-rooted polynomials) -/

open Polynomial in
theorem rh_of_realRooted_polynomials_vendored (p : ℕ → ℂ[X]) (hroots : ∀ k z, (p k).eval z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly (fun k z => (p k).eval z) xiLine atTop) :
    _root_.RiemannHypothesis :=
  rh_of_realRooted_approximants (fun k z => (p k).eval z) (fun k => (p k).differentiable) hroots hconv

/-! ## Face 3: de Bruijn–Newman -/

/-- A sequence of times `t k` with `H (t k)` entire and real-rooted and `H (t k) → c·Ξ`
(thesis `RealRootedClosed.rh_of_zero_mem`, the `0 ∈ closure RealRootedTimes` direction). -/
theorem rh_of_deBruijn_sequence_vendored (H : ℝ → ℂ → ℂ) (t : ℕ → ℝ) (c : ℂ) (hc : c ≠ 0)
    (hd : ∀ x, Differentiable ℂ (H x))
    (hreal : ∀ k z, H (t k) z = 0 → z.im = 0)
    (hconv : TendstoLocallyUniformly (fun k z => H (t k) z) (fun z => c * xiLine z) atTop) :
    _root_.RiemannHypothesis := by
  refine rh_of_realRooted_approximants (fun k z => c⁻¹ * H (t k) z) (fun k => (hd (t k)).const_mul _)
    (fun k z hz => hreal k z ?_) ?_
  · simpa [hc] using hz
  · have hg : UniformContinuous (fun w : ℂ => c⁻¹ * w) :=
      (LipschitzWith.uniformContinuous (K := ‖c⁻¹‖₊) (by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
        simp))
    have h := hg.comp_tendstoLocallyUniformly hconv
    have hfun : ((fun w : ℂ => c⁻¹ * w) ∘ fun z => c * xiLine z) = xiLine := by
      funext z; simp [Function.comp, ← mul_assoc, inv_mul_cancel₀ hc]
    rw [hfun] at h
    exact h

end RH.ConnectLeeYang
