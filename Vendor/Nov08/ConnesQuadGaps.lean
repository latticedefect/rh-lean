-- VENDORED from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps): the module laid out at Gate A as Plans.Nov08.ConnesQuadGaps, minus the
-- declarations frozen in ['Def_U63_ConnesQuadGaps'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib
import Theorems.Thm_RH_ConnesVS_theorem_6_1
import Theorems.Thm_RH_ConnesVS_summable_inv_one_add_sq
import Theorems.Thm_RH_ConnesVS_tsum_extZ_sub_sq
import Definitions.Def_U63_ConnesQuadGaps

/-!
# Gaps: Theorem 6.1 of Connes–van Suijlekom without the side hypothesis, and in the paper's function form

Tom: "okkay formalize and see how they compare to the sealed and intake", "we have the lean mcp".

Reference: Connes–van Suijlekom, *Quadratic forms, real zeros and echoes of the spectral action*, arXiv:2511.23257
(`literature/papers/connes2025quadraticforms.pdf`), Theorem 6.1, p. 13. Against the sealed `RH.ConnesVS.theorem_6_1`: its side
hypothesis `hU` follows from `ξ ≠ 0` (`hU_of_ne_zero`), and `ξ ≠ 0` already follows from H3 (`ne_zero_of_H3`); the series
transform `ftl2 ξ` is the Fourier transform on `[0, 1]` of `g ∈ L²(0, 1]` with Fourier coefficients `ξ` off `2πℤ`
(`ftOn01_eq_ftl2`; at `z = 2πm` the sealed `hk` is `0` for every `k`, so `ftl2 ξ (2πm) = 0`), which gives the theorem in
the paper's function form (`theorem_6_1_L2`).

Intake (not built). Compile from the repository root: `lake env lean intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean`.
-/

namespace RH.ConnesVSQuad

open Filter Topology Complex Matrix
open RH.ConnesVS

/-- On the line `z = 2πm + iy` the kernel is `h_z(k) = (e^y - 1)/(y + 2πi(k - m))`. -/
lemma hk_line_vendored (m k : ℤ) (y : ℝ) :
    hk ((2 * Real.pi * m : ℂ) + y * I) k
      = ((Real.exp y - 1 : ℝ) : ℂ) /
          ((y : ℂ) + ((2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) : ℂ) * I) := by
  unfold hk
  have e1 : -(I * ((2 * Real.pi * m : ℂ) + y * I)) = (y : ℂ) - (m : ℂ) * (2 * Real.pi * I) := by
    ring_nf; simp [I_sq]
  rw [e1, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, ← Complex.ofReal_exp]
  congr 1
  · push_cast; ring
  · push_cast; ring_nf; simp [I_sq]

/-- For `0 < y ≤ 1`, on the line `z = 2πm + iy`: `‖h_z(k)‖² ≤ 4/(1 + (k - m)²)`. -/
lemma norm_hk_line_sq_le_vendored (m k : ℤ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ‖hk ((2 * Real.pi * m : ℂ) + y * I) k‖ ^ 2 ≤ 4 / (1 + ((k - m : ℤ) : ℝ) ^ 2) := by
  rw [hk_line_vendored, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, Complex.sq_norm,
    Complex.normSq_add_mul_I]
  set j : ℝ := ((k - m : ℤ) : ℝ)
  have hE : |Real.exp y - 1| ≤ 2 * y := by
    have := Real.abs_exp_sub_one_le (x := y) (by rw [abs_of_pos hy0]; exact hy1)
    rwa [abs_of_pos hy0] at this
  have hE2 : |Real.exp y - 1| ^ 2 ≤ 4 * y ^ 2 := by
    have h0 : 0 ≤ |Real.exp y - 1| := abs_nonneg _
    nlinarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hD : y ^ 2 * (1 + j ^ 2) ≤ y ^ 2 + (2 * Real.pi * j) ^ 2 := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hj : 0 ≤ j ^ 2 := sq_nonneg j
    have hp : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    have h4 : j ^ 2 ≤ (2 * Real.pi * j) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hp hj]
    nlinarith [mul_le_mul_of_nonneg_right hy2 hj]
  have hDpos : 0 < y ^ 2 + (2 * Real.pi * j) ^ 2 := by positivity
  have h1j : 0 < 1 + j ^ 2 := by positivity
  rw [div_le_div_iff₀ hDpos h1j]
  have hy2pos : 0 < y ^ 2 := by positivity
  calc |Real.exp y - 1| ^ 2 * (1 + j ^ 2) ≤ 4 * y ^ 2 * (1 + j ^ 2) := by gcongr
    _ = 4 * (y ^ 2 * (1 + j ^ 2)) := by ring
    _ ≤ 4 * (y ^ 2 + (2 * Real.pi * j) ^ 2) := by gcongr

/-- The kernel at `2πm + iy` tends to `1` at `k = m` and to `0` at `k ≠ m` as `y → 0⁺`. -/
lemma tendsto_hk_line_vendored (m k : ℤ) :
    Tendsto (fun y : ℝ => hk ((2 * Real.pi * m : ℂ) + y * I) k) (𝓝[>] 0)
      (𝓝 (if k = m then 1 else 0)) := by
  simp_rw [hk_line_vendored]
  split_ifs with hkm
  · subst hkm
    have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
    simp only [zero_add, Real.exp_zero, smul_eq_mul] at hd
    have hc := (Complex.continuous_ofReal.tendsto 1).comp hd
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply, sub_self, Int.cast_zero, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero]
    push_cast
    rw [div_eq_inv_mul]
  · have hc : (2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) ≠ 0 := by
      have : ((k - m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hkm
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) this
    have hden : ((0 : ℝ) : ℂ) + ((2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) : ℂ) * I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hc (by simpa using this)
    have hnum : Tendsto (fun y : ℝ => ((Real.exp y - 1 : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((Real.exp 0 - 1 : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.sub continuous_const)).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hdn : Tendsto (fun y : ℝ => (y : ℂ) + ((2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) : ℂ) * I)
        (𝓝[>] 0) (𝓝 (((0 : ℝ) : ℂ) + ((2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) : ℂ) * I)) :=
      (((Complex.continuous_ofReal.add continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
    convert hnum.div hdn hden using 2 <;> simp

/-- For square-summable `ξ`, `ftl2 ξ (2πm + iy) → ξ m` as `y → 0⁺` (dominated convergence, bound
`ξ_k² + 4/(1 + (k - m)²)`). -/
theorem tendsto_ftl2_line_vendored (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2) (m : ℤ) :
    Tendsto (fun y : ℝ => ftl2 ξ ((2 * Real.pi * m : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (ξ m : ℂ)) := by
  have hlim : (ξ m : ℂ) = ∑' k : ℤ, (if k = m then (ξ k : ℂ) else 0) :=
    (tsum_ite_eq m (fun k => (ξ k : ℂ))).symm
  rw [hlim]
  unfold ftl2
  have hS : Summable fun k : ℤ => 1 / (1 + ((k - m : ℤ) : ℝ) ^ 2) :=
    (Equiv.subRight m).summable_iff.mpr summable_inv_one_add_sq
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => ξ k ^ 2 + 4 / (1 + ((k - m : ℤ) : ℝ) ^ 2))
    (hξ.add ((hS.mul_left 4).congr fun k => by ring)) (fun k => ?_) ?_
  · have h := (tendsto_hk_line_vendored m k).const_mul (ξ k : ℂ)
    split_ifs at h ⊢ with hkm
    · simpa using h
    · simpa using h
  · have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with y hy k
    have hb := norm_hk_line_sq_le_vendored m k hy.1 hy.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ ‖hk ((2 * Real.pi * m : ℂ) + y * I) k‖ := norm_nonneg _
    have ha : |ξ k| ^ 2 = ξ k ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|ξ k| - ‖hk ((2 * Real.pi * m : ℂ) + y * I) k‖), abs_nonneg (ξ k)]

/-- A nonzero square-summable `ξ` has `ftl2 ξ` nonzero somewhere in the open upper half-plane.
This discharges the hypothesis `hU` of `RH.ConnesVS.theorem_6_1`, which the paper's Theorem 6.1
does not carry: `ftl2 ξ (2πm + iy) → ξ m` as `y → 0⁺`, so vanishing on `Im z > 0` forces `ξ = 0`. -/
theorem hU_of_ne_zero_vendored (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2) (h0 : ξ ≠ 0) :
    ∃ z₁ : ℂ, 0 < z₁.im ∧ RH.ConnesVS.ftl2 ξ z₁ ≠ 0 := by
  by_contra hcon
  have hvan : ∀ z : ℂ, 0 < z.im → ftl2 ξ z = 0 := fun z hz => by
    by_contra h
    exact hcon ⟨z, hz, h⟩
  apply h0
  funext m
  have hzero : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), ftl2 ξ ((2 * Real.pi * m : ℂ) + (y : ℂ) * I) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hvan _ (by simpa using hy)
  have h2 : Tendsto (fun y : ℝ => ftl2 ξ ((2 * Real.pi * m : ℂ) + y * I)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hzero)
  have := tendsto_nhds_unique (tendsto_ftl2_line_vendored ξ hξ m) h2
  simpa using this

section
open Finset Matrix

/-- Theorem 6.1 of Connes–van Suijlekom for the series transform `ftl2`, with `theorem_6_1`'s
hypothesis `hU` replaced by `ξ ≠ 0`: under the special-form kernel `q` and the bounds H1, H2, H3
on its truncations, for a nonzero even square-summable `ξ`, every zero of `ftl2 ξ` is real. -/
theorem theorem_6_1'_vendored {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (h0 : ξ ≠ 0) :
    ∀ z : ℂ, ftl2 ξ z = 0 → z.im = 0 :=
  theorem_6_1 hq lam δ hδ ξ hξ H1 H2 H3 hev (hU_of_ne_zero_vendored ξ hξ h0)

/-- The hypothesis H3 of Theorem 6.1 forces `ξ ≠ 0`: it gives unit vectors `u` with
`Σ (u_k - ξ_k)² < 1/4`, impossible for `ξ = 0`. -/
theorem ne_zero_of_H3_vendored {q : ℤ → ℤ → ℝ} {lam : ℝ} (ξ : ℤ → ℝ)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε) :
    ξ ≠ 0 := by
  rintro rfl
  obtain ⟨N, u, -, hu1, hu2, -⟩ := H3 (1 / 2) (by norm_num)
  have h0 : ∀ k, (0 : ℤ → ℝ) k = extZ (0 : Idx N → ℝ) k := fun k => by simp [extZ]
  simp_rw [h0, tsum_extZ_sub_sq, sub_zero, hu1] at hu2
  norm_num at hu2

/-- Theorem 6.1 of Connes–van Suijlekom for the series transform `ftl2`, with no hypothesis beyond
the paper's: the special-form kernel `q`, the bounds H1, H2, H3 on its truncations, `ξ` even and
square-summable. Every zero of `ftl2 ξ` is real. -/
theorem theorem_6_1''_vendored {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε)
    (hev : ∀ k, ξ (-k) = ξ k) :
    ∀ z : ℂ, ftl2 ξ z = 0 → z.im = 0 :=
  theorem_6_1'_vendored hq lam δ hδ ξ hξ H1 H2 H3 hev (ne_zero_of_H3_vendored ξ H3)

end

section L2
open MeasureTheory AddCircle

/-- `∫₀¹ e^{-izt} e^{2πikt} dt = h_z(k)` for `z ≠ 2πk`. -/
lemma integral_exp_fourier_vendored (z : ℂ) (k : ℤ) (hz : z ≠ 2 * Real.pi * k) :
    ∫ t in (0:ℝ)..1, Complex.exp (-(I * z * t)) * fourier k (t : AddCircle (1:ℝ)) = hk z k := by
  have hc : I * (2 * Real.pi * k - z) ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.mpr (Ne.symm hz))
  have h1 : ∀ t : ℝ, Complex.exp (-(I * z * t)) * fourier k (t : AddCircle (1:ℝ))
      = Complex.exp ((I * (2 * Real.pi * k - z)) * t) := by
    intro t
    rw [fourier_coe_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [h1]
  rw [integral_exp_mul_complex hc]
  unfold hk
  have e : I * (2 * Real.pi * k - z) * ((1:ℝ) : ℂ) = -(I * z) + k * (2 * Real.pi * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp

/-- The weight `t ↦ conj (e^{-izt})` is square-integrable on `(0, 1]`. -/
lemma memLp_conj_exp_vendored (z : ℂ) :
    MemLp (fun t : ℝ => starRingEnd ℂ (Complex.exp (-(I * z * t)))) 2
      (volume.restrict (Set.Ioc (0:ℝ) (0 + 1))) := by
  refine MemLp.of_bound (by fun_prop) (Real.exp ‖z‖)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  rw [Complex.norm_conj, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-(I * z * (t : ℂ))).re = z.im * t := by simp
  rw [hre]
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := by simpa using ht.2
  calc z.im * t ≤ |z.im| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
    _ ≤ |z.im| * 1 := by gcongr
    _ ≤ ‖z‖ := by simpa using Complex.abs_im_le_norm z







/-- The `L²` class of the lift of `g ∈ L²(0, 1]` has the Fourier coefficients
`∫₀¹ g(t) e^{-2πikt} dt` of `g`. -/
lemma fourierCoeff_toLp_liftIoc_vendored {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1)))
    (k : ℤ) :
    fourierCoeff ((memLp_liftIoc_one hg).toLp _ : AddCircle (1:ℝ) → ℂ) k
      = fourierCoeffOn zero_lt_one g k := by
  have h1 : fourierCoeff ((memLp_liftIoc_one hg).toLp _ : AddCircle (1:ℝ) → ℂ) k
      = fourierCoeff (liftIoc 1 0 g) k := by
    unfold fourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [(memLp_liftIoc_one hg).coeFn_toLp] with x hx
    rw [hx]
  rw [h1, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  congr 1 <;> simp

/-- Real Fourier coefficients `ξ` of `g ∈ L²(0, 1]` are square-summable (Parseval). -/
lemma summable_sq_of_fourierCoeffOn_vendored (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℤ → ℝ) (hcoef : ∀ k, fourierCoeffOn zero_lt_one g k = ξ k) :
    Summable fun k => ξ k ^ 2 := by
  refine (hasSum_sq_fourierCoeff ((memLp_liftIoc_one hg).toLp _)).summable.congr fun k => ?_
  rw [fourierCoeff_toLp_liftIoc_vendored hg, hcoef, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For `g ∈ L²(0, 1]` whose Fourier coefficients `∫₀¹ g(t) e^{-2πikt} dt` are the real numbers `ξ_k`,
the Fourier transform `∫₀¹ g(t) e^{-izt} dt` equals the series transform `ftl2 ξ z` at every
`z ∉ 2πℤ`. This identifies the transform of `RH.ConnesVS.theorem_6_1` with the Fourier transform of
the paper's eigenfunction in `L²[0, 1]`. -/
theorem ftOn01_eq_ftl2_vendored (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℤ → ℝ)
    (hcoef : ∀ k, fourierCoeffOn zero_lt_one g k = ξ k) (z : ℂ)
    (hz : ∀ k : ℤ, z ≠ 2 * Real.pi * k) :
    ftOn01 g z = ftl2 ξ z := by
  have hvol := volume_eq_haarAddCircle_one
  have hF := memLp_liftIoc_one hg
  have hW : MemLp (liftIoc 1 0 fun t : ℝ => starRingEnd ℂ (Complex.exp (-(I * z * t)))) 2
      (haarAddCircle (T := 1)) := hvol ▸ (memLp_conj_exp_vendored z).memLp_liftIoc
  set f : Lp ℂ 2 (haarAddCircle (T := 1)) := hF.toLp _ with hf
  set W : Lp ℂ 2 (haarAddCircle (T := 1)) := hW.toLp _
  have hcf : ∀ k, fourierCoeff (f : AddCircle (1:ℝ) → ℂ) k = ξ k := fun k => by
    rw [hf, fourierCoeff_toLp_liftIoc_vendored hg, hcoef]
  -- pairing `W` with `f` is the Fourier transform of `g`
  have hWf : inner ℂ W f = ftOn01 g z := by
    rw [L2.inner_def]
    have h1 : ∫ x, inner ℂ (W x) (f x) ∂haarAddCircle
        = ∫ x, liftIoc 1 0 (fun t : ℝ => g t * Complex.exp (-(I * z * t))) x ∂haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp, hW.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply]
      simp [liftIoc]
    rw [h1, ← hvol, integral_liftIoc_eq_intervalIntegral, zero_add]
    rfl
  -- pairing `W` with the `k`-th Fourier mode is the kernel `hk z k`
  have hWe : ∀ k : ℤ, inner ℂ W (fourierLp 2 k) = hk z k := by
    intro k
    rw [L2.inner_def, ← integral_exp_fourier_vendored z k (hz k)]
    have h1 : ∫ x, inner ℂ (W x) ((fourierLp 2 k : Lp ℂ 2 (haarAddCircle (T := 1))) x)
          ∂haarAddCircle
        = ∫ x, liftIoc 1 0
            (fun t : ℝ => Complex.exp (-(I * z * t)) * fourier k (t : AddCircle (1:ℝ))) x
          ∂haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp 2 k, hW.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply]
      simp only [liftIoc, Function.comp_apply, Set.domRestrict_apply, Complex.conj_conj,
        coe_equivIoc]
      ring
    rw [h1, ← hvol, integral_liftIoc_eq_intervalIntegral, zero_add]
  have hsum := (hasSum_fourier_series_L2 f).mapL (innerSL ℂ W)
  simp only [innerSL_apply_apply, inner_smul_right, hcf, hWe, hWf] at hsum
  exact hsum.tsum_eq.symm

section
open Finset Matrix

/-- Theorem 6.1 of Connes–van Suijlekom in the paper's form, on `[0, 1]`: let `g ∈ L²(0, 1]` have real
Fourier coefficients `ξ_k = ∫₀¹ g(t) e^{-2πikt} dt`, even in `k`; under the special-form kernel `q`
and the bounds H1, H2, H3 on its truncations, every zero of the Fourier transform
`ĝ(z) = ∫₀¹ g(t) e^{-izt} dt` is real. -/
theorem theorem_6_1_L2_vendored {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam δ : ℝ)
    (hδ : 0 < δ) (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℤ → ℝ)
    (hcoef : ∀ k, fourierCoeffOn zero_lt_one g k = ξ k)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lam + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam + ε)
    (hev : ∀ k, ξ (-k) = ξ k) :
    ∀ z : ℂ, ftOn01 g z = 0 → z.im = 0 := by
  intro z hz0
  have hξ := summable_sq_of_fourierCoeffOn_vendored g hg ξ hcoef
  by_contra hne
  have hz : ∀ k : ℤ, z ≠ 2 * Real.pi * k := fun k h => hne (by rw [h]; simp)
  rw [ftOn01_eq_ftl2_vendored g hg ξ hcoef z hz] at hz0
  exact hne (theorem_6_1''_vendored hq lam δ hδ ξ hξ H1 H2 H3 hev z hz0)

end

end L2

end RH.ConnesVSQuad

#print axioms RH.ConnesVSQuad.hk_line_vendored
#print axioms RH.ConnesVSQuad.norm_hk_line_sq_le_vendored
#print axioms RH.ConnesVSQuad.tendsto_hk_line_vendored
#print axioms RH.ConnesVSQuad.tendsto_ftl2_line_vendored
#print axioms RH.ConnesVSQuad.hU_of_ne_zero_vendored
#print axioms RH.ConnesVSQuad.theorem_6_1'_vendored
#print axioms RH.ConnesVSQuad.ne_zero_of_H3_vendored
#print axioms RH.ConnesVSQuad.theorem_6_1''_vendored
#print axioms RH.ConnesVSQuad.integral_exp_fourier_vendored
#print axioms RH.ConnesVSQuad.memLp_conj_exp_vendored
#print axioms RH.ConnesVSQuad.volume_eq_haarAddCircle_one
#print axioms RH.ConnesVSQuad.memLp_liftIoc_one
#print axioms RH.ConnesVSQuad.fourierCoeff_toLp_liftIoc_vendored
#print axioms RH.ConnesVSQuad.summable_sq_of_fourierCoeffOn_vendored
#print axioms RH.ConnesVSQuad.ftOn01_eq_ftl2_vendored
#print axioms RH.ConnesVSQuad.theorem_6_1_L2_vendored
