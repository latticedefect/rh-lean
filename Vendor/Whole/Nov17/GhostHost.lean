-- VENDORED from intake/raw/plans_2026-11-17/ghost_parity/GhostHost.lean@eae8e1d3b (whole file, sealed as it is; source sha256 4e334438d436aff154e815999aca662792b708a4a1994e93f6b831a04afacc0f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov05.EFBridge
import Vendor.Whole.Nov01.KreinGuptaBleuler
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Tower_DoorCascade
import Definitions.Def_U63_ConnesQuadHelicity
import Theorems.Thm_RH_Thesis_Reflection_rh_iff_reflect_fixed
import Theorems.Thm_RH_Hub_leaf_iff_thesisRH
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# Hosts for the Weil form in which the reflection in the critical line is manifest

After Bateman–Turok's hidden ghost parity, two hosts in which the reflection `ρ ↦ 1 − ρ̄` acts as a ghost parity.
In the zero-side host the coordinates are indexed by the zeros, the Krein form is `[u, v] = Σ m_i u_i conj(v_{σ i})`
and the ghost parity is `κ u = u ∘ σ`. A window's coordinate at a zero is `coshPart + i · sinhPart`, and its ghost
part has Krein square `−Σ m (Im u)²`. In the prime-side host the Schwartz functions on `ℝ` carry the Fourier transform
as ghost parity, and the theta map `theta f w = e^{w/2} Σ_n f(n e^w)` turns it into the reflection `w ↦ −w`
(`theta_fourier`). The door `rh_iff_ghost_free` says that the Riemann hypothesis holds exactly when the ghost parity
fixes every nontrivial zero.
-/

namespace RH.GhostParity

open ComplexConjugate

/-! ## The zero-side host

A Krein space on coordinates indexed by the zeros, in which the reflection in the critical line is a permutation of
the index and the ghost parity is the map it induces on coordinates.
-/

/-- A zero-side host: an index type `ι` for the zeros, an involution `σ` of the index (the reflection in the critical
line), weights `m ≥ 0` (multiplicities) with `m (σ i) = m i`, and spectral parameters `lam` with
`lam (σ i) = conj (lam i)`. It is the space of the ghost-parity route in which the reflection is manifest. -/
structure ZeroHost (ι : Type*) [Fintype ι] where
  σ : ι → ι
  σσ : ∀ i, σ (σ i) = i
  m : ι → ℝ
  m_nonneg : ∀ i, 0 ≤ m i
  m_σ : ∀ i, m (σ i) = m i
  lam : ι → ℂ
  lam_σ : ∀ i, lam (σ i) = conj (lam i)

namespace ZeroHost

variable {ι : Type*} [Fintype ι] (Z : ZeroHost ι)

/-- The Krein form of the host, `[u, v] = Σ_i m_i u_i conj(v_{σ i})`. Part of the zero-side host, on the ghost-parity
route. -/
noncomputable def krein (u v : ι → ℂ) : ℂ := ∑ i, (Z.m i : ℂ) * u i * conj (v (Z.σ i))

/-- The ghost parity `κ u = u ∘ σ`, which permutes the coordinates by the reflection. Part of the zero-side host, on
the ghost-parity route. -/
def kappa (u : ι → ℂ) : ι → ℂ := fun i => u (Z.σ i)

/-- The generator `D u = lam · u`, which multiplies each coordinate by its spectral parameter. Part of the zero-side
host, on the ghost-parity route. -/
def D (u : ι → ℂ) : ι → ℂ := fun i => Z.lam i * u i

/-- The involution `σ` of the index, as a permutation. Part of the zero-side host, on the ghost-parity route. -/
def σPerm : Equiv.Perm ι := Function.Involutive.toPerm Z.σ Z.σσ

/-- The permutation `σPerm` sends `i` to `σ i`. Part of the zero-side host, on the ghost-parity route. -/
theorem σPerm_apply (i : ι) : Z.σPerm i = Z.σ i := rfl

/-- The ghost parity is an involution: `κ (κ u) = u`. Part of the zero-side host, on the ghost-parity route. -/
theorem kappa_kappa (u : ι → ℂ) : Z.kappa (Z.kappa u) = u := by
  funext i; simp [kappa, Z.σσ]

/-- Pairing with a ghost-parity image removes the reflection from the Krein form: `[u, κ v] = Σ_i m_i u_i conj(v_i)`.
Part of the zero-side host, on the ghost-parity route. -/
theorem krein_kappa (u v : ι → ℂ) : Z.krein u (Z.kappa v) = ∑ i, (Z.m i : ℂ) * u i * conj (v i) := by
  simp [krein, kappa, Z.σσ]

/-- The ghost parity is a fundamental symmetry of the Krein form: `[u, κ u]` is the real number `Σ_i m_i |u_i|²`. Part
of the zero-side host, on the ghost-parity route. -/
theorem krein_kappa_self (u : ι → ℂ) :
    Z.krein u (Z.kappa u) = ((∑ i, Z.m i * Complex.normSq (u i) : ℝ) : ℂ) := by
  rw [krein_kappa]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Complex.mul_conj]

/-- The κ-norm `Σ_i m_i |u_i|²` is nonnegative, since the weights are. Part of the zero-side host, on the ghost-parity
route. -/
theorem kappaNorm_nonneg (u : ι → ℂ) : 0 ≤ ∑ i, Z.m i * Complex.normSq (u i) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Z.m_nonneg i) (Complex.normSq_nonneg _)

/-- The Krein form is Hermitian: `[v, u] = conj [u, v]`. Part of the zero-side host, on the ghost-parity route. -/
theorem krein_conj_symm (u v : ι → ℂ) : Z.krein v u = conj (Z.krein u v) := by
  unfold krein
  rw [map_sum]
  refine (Fintype.sum_equiv Z.σPerm _ _ fun i => ?_).symm
  simp only [σPerm_apply, Z.σσ, Z.m_σ, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- The Krein form is additive in its first argument: `[u + u', v] = [u, v] + [u', v]`. Part of the zero-side host, on
the ghost-parity route. -/
theorem krein_add_left (u u' v : ι → ℂ) : Z.krein (u + u') v = Z.krein u v + Z.krein u' v := by
  unfold krein; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.add_apply]; ring

/-- The Krein form is additive in its second argument: `[u, v + v'] = [u, v] + [u, v']`. Part of the zero-side host,
on the ghost-parity route. -/
theorem krein_add_right (u v v' : ι → ℂ) : Z.krein u (v + v') = Z.krein u v + Z.krein u v' := by
  unfold krein; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.add_apply, map_add]; ring

/-- The generator is self-adjoint for the Krein form: `[D u, v] = [u, D v]`. Part of the zero-side host, on the
ghost-parity route. -/
theorem krein_D (u v : ι → ℂ) : Z.krein (Z.D u) v = Z.krein u (Z.D v) := by
  unfold krein D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Z.lam_σ, Complex.conj_conj]; ring

/-- An eigenvector of the generator at a non-real value is null, the Krein-space fact behind Turok's null part: if
`D u = μ u` and `Im μ ≠ 0`, then `[u, u] = 0`. Part of the zero-side host, on the ghost-parity route. -/
theorem krein_null_of_eigen {u : ι → ℂ} {μ : ℂ} (hu : Z.D u = μ • u) (hμ : μ.im ≠ 0) : Z.krein u u = 0 := by
  have h1 : Z.krein (Z.D u) u = μ * Z.krein u u := by
    rw [hu]; unfold krein; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : Z.krein u (Z.D u) = conj μ * Z.krein u u := by
    rw [hu]; unfold krein; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  have h3 := Z.krein_D u u
  rw [h1, h2] at h3
  have h4 : (μ - conj μ) * Z.krein u u = 0 := by rw [sub_mul, h3, sub_self]
  rcases mul_eq_zero.mp h4 with h | h
  · exfalso; apply hμ
    have := congrArg Complex.im h
    simp [Complex.sub_im, Complex.conj_im] at this
    linarith
  · exact h

/-- A vector `u` is real when `u (σ i) = conj (u i)` for every index `i`, the condition a window's vector satisfies.
Part of the zero-side host, on the ghost-parity route. -/
def IsReal (u : ι → ℂ) : Prop := ∀ i, u (Z.σ i) = conj (u i)

/-- The even part of a vector: its real part `Re u`, coordinate by coordinate. Part of the zero-side host, on the
ghost-parity route. -/
noncomputable def evenPart (u : ι → ℂ) : ι → ℂ := fun i => ((u i).re : ℂ)

/-- The ghost part of a vector: `i · Im u`, coordinate by coordinate. Part of the zero-side host, on the ghost-parity
route. -/
noncomputable def ghostPart (u : ι → ℂ) : ι → ℂ := fun i => ((u i).im : ℂ) * Complex.I

omit [Fintype ι] in
/-- Every vector is the sum of its even part and its ghost part: `evenPart u + ghostPart u = u`. Part of the zero-side
host, on the ghost-parity route. -/
theorem even_add_ghost (u : ι → ℂ) : evenPart u + ghostPart u = u := by
  funext i; simp [evenPart, ghostPart, Complex.re_add_im]

/-- For a real vector the ghost parity fixes the even part: `κ (evenPart u) = evenPart u`. Part of the zero-side host,
on the ghost-parity route. -/
theorem kappa_evenPart {u : ι → ℂ} (hu : Z.IsReal u) : Z.kappa (evenPart u) = evenPart u := by
  funext i; simp [kappa, evenPart, hu i]

/-- For a real vector the ghost parity negates the ghost part: `κ (ghostPart u) = −ghostPart u`. Part of the zero-side
host, on the ghost-parity route. -/
theorem kappa_ghostPart {u : ι → ℂ} (hu : Z.IsReal u) : Z.kappa (ghostPart u) = -ghostPart u := by
  funext i; simp [kappa, ghostPart, hu i]

/-- For a real vector `Σ_i m_i (Re u_i)(Im u_i) = 0`, because the terms at `i` and at `σ i` cancel. Part of the
zero-side host, on the ghost-parity route. -/
theorem sum_re_im_eq_zero {u : ι → ℂ} (hu : Z.IsReal u) : ∑ i, Z.m i * ((u i).re * (u i).im) = 0 := by
  have h : ∑ i, Z.m i * ((u i).re * (u i).im) = -∑ i, Z.m i * ((u i).re * (u i).im) := by
    conv_lhs => rw [← Fintype.sum_equiv Z.σPerm (fun i => Z.m (Z.σPerm i) * ((u (Z.σPerm i)).re *
      (u (Z.σPerm i)).im)) _ fun _ => rfl]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [σPerm_apply, Z.m_σ, hu i, Complex.conj_re, Complex.conj_im]; ring
  linarith

/-- The Krein square of a real vector is `[u, u] = Σ_i m_i ((Re u_i)² − (Im u_i)²)`. Part of the zero-side host, on
the ghost-parity route. -/
theorem krein_self_of_isReal {u : ι → ℂ} (hu : Z.IsReal u) :
    Z.krein u u = ((∑ i, Z.m i * ((u i).re ^ 2 - (u i).im ^ 2) : ℝ) : ℂ) := by
  have e : Z.krein u u = ∑ i, (Z.m i : ℂ) * u i ^ 2 := by
    unfold krein; refine Finset.sum_congr rfl fun i _ => ?_; rw [hu i, Complex.conj_conj]; ring
  rw [e]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, sq]
  · simp only [Complex.im_sum, Complex.ofReal_im]
    have h0 := Z.sum_re_im_eq_zero hu
    have : ∑ i, ((Z.m i : ℂ) * u i ^ 2).im = 2 * ∑ i, Z.m i * ((u i).re * (u i).im) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.mul_im, sq]; ring
    rw [this, h0, mul_zero]

/-- For a real vector the ghost part has Krein square `[ghostPart u, ghostPart u] = −Σ_i m_i (Im u_i)²`. Part of the
zero-side host, on the ghost-parity route. -/
theorem krein_ghost_self {u : ι → ℂ} (hu : Z.IsReal u) :
    Z.krein (ghostPart u) (ghostPart u) = ((-∑ i, Z.m i * (u i).im ^ 2 : ℝ) : ℂ) := by
  unfold krein ghostPart
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu i]
  simp only [Complex.conj_im, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]; ring

/-- For a real vector the even part and the ghost part are orthogonal: `[evenPart u, ghostPart u] = 0`. Part of the
zero-side host, on the ghost-parity route. -/
theorem krein_even_ghost {u : ι → ℂ} (hu : Z.IsReal u) : Z.krein (evenPart u) (ghostPart u) = 0 := by
  have e : Z.krein (evenPart u) (ghostPart u) =
      Complex.I * ((∑ i, Z.m i * ((u i).re * (u i).im) : ℝ) : ℂ) := by
    unfold krein evenPart ghostPart
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i]
    simp only [Complex.conj_im, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, Z.sum_re_im_eq_zero hu]; simp

/-- Turok's weak ghost symmetry in the host: if `u = b + c` with `b` fixed by the ghost parity, `c` null and
`[b, c] = 0`, then `[u, u]` is the real number `Σ_i m_i |b_i|²`. Part of the zero-side host, on the ghost-parity
route. -/
theorem weakGhost_nonneg {u b c : ι → ℂ} (huc : u = b + c) (hb : Z.kappa b = b)
    (hcc : Z.krein c c = 0) (hbc : Z.krein b c = 0) :
    Z.krein u u = ((∑ i, Z.m i * Complex.normSq (b i) : ℝ) : ℂ) := by
  have hcb : Z.krein c b = 0 := by rw [Z.krein_conj_symm, hbc, map_zero]
  rw [huc, Z.krein_add_left, Z.krein_add_right, Z.krein_add_right, hbc, hcb, hcc]
  have : Z.krein b b = Z.krein b (Z.kappa b) := by rw [hb]
  rw [this, Z.krein_kappa_self]; ring

end ZeroHost

/-! ## The zero-side coordinates of a window

For `ζ`, a window's coordinate at a zero `ρ` is `coshPart g ρ + i · sinhPart g ρ`. The reflection `ρ ↦ 1 − ρ̄` fixes
the first part and negates the second, so a window's vector is real for the host.
-/

open RH.EFBridge

/-- Reflection in the critical line, `ρ ↦ 1 − ρ̄`, fixes `coshPart g ρ`. Part of the zero-side coordinates of a
window, on the ghost-parity route. -/
theorem coshPart_reflect (g : ℝ → ℝ) (ρ : ℂ) : coshPart g (1 - conj ρ) = coshPart g ρ := by
  unfold coshPart
  congr 1; funext t
  have h1 : (1 - conj ρ).re - 1 / 2 = -(ρ.re - 1 / 2) := by simp; ring
  have h2 : (1 - conj ρ).im = ρ.im := by simp
  rw [h1, h2, neg_mul, Real.cosh_neg]

/-- Reflection in the critical line, `ρ ↦ 1 − ρ̄`, negates `sinhPart g ρ`. Part of the zero-side coordinates of a
window, on the ghost-parity route. -/
theorem sinhPart_reflect (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g (1 - conj ρ) = -sinhPart g ρ := by
  unfold sinhPart
  rw [← MeasureTheory.integral_neg]
  congr 1; funext t
  have h1 : (1 - conj ρ).re - 1 / 2 = -(ρ.re - 1 / 2) := by simp; ring
  have h2 : (1 - conj ρ).im = ρ.im := by simp
  rw [h1, h2, neg_mul, Real.sinh_neg]
  ring

/-- A window's coordinate at a zero `ρ`: `coshPart g ρ + i · sinhPart g ρ`. Part of the zero-side coordinates of a
window, on the ghost-parity route. -/
noncomputable def windowVector (g : ℝ → ℝ) (ρ : ℂ) : ℂ := (coshPart g ρ : ℂ) + (sinhPart g ρ : ℂ) * Complex.I

/-- A window's vector is real for the reflection: its coordinate at `1 − ρ̄` is the conjugate of its coordinate at
`ρ`. Part of the zero-side coordinates of a window, on the ghost-parity route. -/
theorem window_vector_reflect (g : ℝ → ℝ) (ρ : ℂ) : windowVector g (1 - conj ρ) = conj (windowVector g ρ) := by
  unfold windowVector
  rw [coshPart_reflect, sinhPart_reflect]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The real part of the square of a window's coordinate at `ρ` is `coshPart g ρ ^ 2 − sinhPart g ρ ^ 2`, the term
with which an off-line zero enters the Weil explicit formula; the ghost coordinate is `sinhPart`. Part of the
zero-side coordinates of a window, on the ghost-parity route. -/
theorem re_sq_window_vector (g : ℝ → ℝ) (ρ : ℂ) :
    (windowVector g ρ ^ 2).re = coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 := by
  unfold windowVector
  simp [sq, Complex.mul_re]

/-! ## The prime-side host: Poisson summation carries `𝓕` to the reflection

Schwartz functions on `ℝ`, with the Fourier transform as ghost parity. The theta map sends them to functions of the
log coordinate, and Poisson summation turns the Fourier transform into the reflection `w ↦ −w`.
-/

open FourierTransform
open scoped SchwartzMap

/-- The Fourier transform of a dilate: for `c > 0`, `𝓕 (f (c ·)) ξ = c⁻¹ 𝓕 f (c⁻¹ ξ)`. Part of the prime-side host, on
the ghost-parity route. -/
theorem fourier_dilate (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun t => f (c * t)) ξ = ((c⁻¹ : ℝ) : ℂ) * 𝓕 f (c⁻¹ * ξ) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => Real.fourierChar (-(u * (c⁻¹ * ξ))) • f u) c
  have e : (fun v : ℝ => Real.fourierChar (-(v * ξ)) • f (c * v)) =
      fun v => (fun u : ℝ => Real.fourierChar (-(u * (c⁻¹ * ξ))) • f u) (c * v) := by
    funext v; congr 2; field_simp
  rw [e, h, abs_of_pos (inv_pos.mpr hc), Complex.real_smul]

/-- A dilate by `c > 0` keeps the decay at infinity: if `g = O(|x| ^ (−b))` there, so is `t ↦ g (c t)`. Part of the
prime-side host, on the ghost-parity route. -/
theorem isBigO_dilate {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c) {b : ℝ}
    (hg : g =O[Filter.cocompact ℝ] fun x => |x| ^ (-b)) :
    (fun t => g (c * t)) =O[Filter.cocompact ℝ] fun x => |x| ^ (-b) := by
  have ht : Filter.Tendsto (fun t : ℝ => c * t) (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
    (Homeomorph.mulLeft₀ c hc.ne').isClosedEmbedding.tendsto_cocompact
  have h1 := hg.comp_tendsto ht
  refine h1.trans ?_
  refine Asymptotics.IsBigO.of_bound (c ^ (-b)) (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg x)]

/-- A Schwartz function is `O(|x| ^ (−2))` at infinity. Part of the prime-side host, on the ghost-parity route. -/
theorem isBigO_rpow_neg_two (f : 𝓢(ℝ, ℂ)) :
    (f : ℝ → ℂ) =O[Filter.cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
  simpa [Real.norm_eq_abs] using f.isBigO_cocompact_rpow (-2)

/-- Poisson summation for a dilate: for a Schwartz function `f` and `c > 0`,
`Σ_{n ∈ ℤ} f(c n) = c⁻¹ Σ_{n ∈ ℤ} 𝓕f(n / c)`. Part of the prime-side host, on the ghost-parity route. -/
theorem poisson_dilate (f : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, f (c * n) = ((c⁻¹ : ℝ) : ℂ) * ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) (c⁻¹ * n) := by
  have hcont : Continuous fun t : ℝ => f (c * t) := f.continuous.comp (continuous_const.mul continuous_id)
  have hF : 𝓕 (fun t : ℝ => f (c * t)) =O[Filter.cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
    have e : 𝓕 (fun t : ℝ => f (c * t)) = fun ξ => ((c⁻¹ : ℝ) : ℂ) * 𝓕 (f : ℝ → ℂ) (c⁻¹ * ξ) := by
      funext ξ; exact fourier_dilate f hc ξ
    rw [e]
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    have h2 : 𝓕 (f : ℝ → ℂ) =O[Filter.cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
      have := (𝓕 f).isBigO_cocompact_rpow (-2)
      simpa [Real.norm_eq_abs, SchwartzMap.fourier_coe] using this
    exact isBigO_dilate (inv_pos.mpr hc) h2
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two
    (isBigO_dilate hc (isBigO_rpow_neg_two f)) hF 0
  simp only [zero_add] at hP
  rw [hP, ← tsum_mul_left]
  congr 1; funext n
  rw [fourier_dilate f hc]
  simp

/-- The theta map `theta f w = e^{w/2} Σ_{n ∈ ℤ} f(n e^w)`, which sends a function on `ℝ` to a function of the log
coordinate `w`. Its term `n = 0` is `e^{w/2} f(0)`, the photon. Part of the prime-side host, on the ghost-parity
route. -/
noncomputable def theta (f : ℝ → ℂ) (w : ℝ) : ℂ := (Real.exp (w / 2) : ℂ) * ∑' n : ℤ, f (n * Real.exp w)

/-- The reflection is manifest in the prime-side host: `theta (𝓕 f) w = theta f (−w)` for a Schwartz function `f`. The
theta map carries the Fourier transform to the reflection `w ↦ −w` of the log line, on which the Weil form's windows
live. Part of the prime-side host, on the ghost-parity route. -/
theorem theta_fourier (f : 𝓢(ℝ, ℂ)) (w : ℝ) : theta (𝓕 (f : ℝ → ℂ)) w = theta f (-w) := by
  have hc : 0 < Real.exp (-w) := Real.exp_pos _
  have hP := poisson_dilate f hc
  have e1 : ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) (n * Real.exp w) = ((Real.exp (-w) : ℝ) : ℂ) * ∑' n : ℤ, f (n * Real.exp (-w)) := by
    have hinv : (Real.exp (-w))⁻¹ = Real.exp w := by rw [Real.exp_neg, inv_inv]
    rw [hinv] at hP
    have hP' : ∑' n : ℤ, f (n * Real.exp (-w)) = ((Real.exp w : ℝ) : ℂ) * ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) (n * Real.exp w) := by
      simpa [mul_comm] using hP
    rw [hP', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  unfold theta
  rw [e1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-- On the theta image the Fourier transform is an involution: `theta (𝓕 (𝓕 f)) w = theta f w`. Part of the prime-side
host, on the ghost-parity route. -/
theorem theta_fourier_fourier (f : 𝓢(ℝ, ℂ)) (w : ℝ) : theta (𝓕 (𝓕 (f : ℝ → ℂ))) w = theta f w := by
  have h := theta_fourier (𝓕 f) w
  rw [SchwartzMap.fourier_coe] at h
  rw [h, theta_fourier f (-w), neg_neg]

/-- A Schwartz function fixed by the Fourier transform has an even theta image: if `𝓕 f = f`, then
`theta f (−w) = theta f w`. The Weil form's windows are even, so they sit in this κ-even part. Part of the prime-side
host, on the ghost-parity route. -/
theorem theta_even_of_fourier_eq (f : 𝓢(ℝ, ℂ)) (hf : 𝓕 (f : ℝ → ℂ) = f) (w : ℝ) : theta f (-w) = theta f w := by
  rw [← theta_fourier f w, hf]

/-- A Schwartz function negated by the Fourier transform has an odd theta image: if `𝓕 f = −f`, then
`theta f (−w) = −theta f w`. Part of the prime-side host, on the ghost-parity route. -/
theorem theta_odd_of_fourier_eq_neg (f : 𝓢(ℝ, ℂ)) (hf : 𝓕 (f : ℝ → ℂ) = -(f : ℝ → ℂ)) (w : ℝ) :
    theta f (-w) = -theta f w := by
  rw [← theta_fourier f w, hf]
  unfold theta
  simp only [Pi.neg_apply, tsum_neg, mul_neg]

/-! ## The host and the Riemann hypothesis

The ghost parity is the reflection `reflect s = 1 − s̄`, and the Riemann hypothesis is that it fixes every nontrivial
zero. An off-line zero pays the hyperbolic form `qHyp`, the photon is the reflection pair `{0, 1}`, and Gupta–Bleuler
physical positivity is the zero-side Krein square.
-/

open RH.Thesis RH.Thesis.Xi

/-- The ghost parity is the reflection `reflect ρ = 1 − ρ̄`: it negates `sinhPart g ρ`. Part of the host read against
the Riemann hypothesis, on the ghost-parity route. -/
theorem sinhPart_reflect' (g : ℝ → ℝ) (ρ : ℂ) :
    sinhPart g (RH.Thesis.Reflection.reflect ρ) = -sinhPart g ρ := by
  unfold RH.Thesis.Reflection.reflect; exact sinhPart_reflect g ρ

/-- The ghost parity is the reflection `reflect`: a window's coordinate at `reflect ρ` is the conjugate of its
coordinate at `ρ`. Part of the host read against the Riemann hypothesis, on the ghost-parity route. -/
theorem windowVector_reflect' (g : ℝ → ℝ) (ρ : ℂ) :
    windowVector g (RH.Thesis.Reflection.reflect ρ) = conj (windowVector g ρ) := by
  unfold RH.Thesis.Reflection.reflect; exact window_vector_reflect g ρ

/-- Mathlib's `RiemannHypothesis` holds if and only if the reflection `reflect s = 1 − s̄` fixes every nontrivial zero
`s`. This is the door of the ghost-parity route: the Riemann hypothesis as the absence of a ghost sector. -/
theorem rh_iff_ghost_free :
    _root_.RiemannHypothesis ↔ ∀ s : ℂ, IsNontrivialZero s → RH.Thesis.Reflection.reflect s = s :=
  (RH.Hub.leaf_iff_mathlibRH.symm.trans RH.Hub.leaf_iff_thesisRH).trans RH.Thesis.Reflection.rh_iff_reflect_fixed

/-- The hyperbolic form `qHyp` on a real pair is `qHyp (a, b) = a ^ 2 − b ^ 2`. Part of the host read against the
Riemann hypothesis, on the ghost-parity route. -/
theorem qHyp_real (a b : ℝ) : RH.DoorCascade.qHyp ((a, b) : ℝ × ℝ) = a ^ 2 - b ^ 2 := by
  simp [RH.DoorCascade.qHyp, Real.norm_eq_abs, sq_abs]

/-- An off-line zero pays the hyperbolic form:
`coshPart g ρ ^ 2 − sinhPart g ρ ^ 2 = qHyp (coshPart g ρ, sinhPart g ρ)`. Part of the host read against the Riemann
hypothesis, on the ghost-parity route. -/
theorem payment_eq_qHyp (g : ℝ → ℝ) (ρ : ℂ) :
    coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 = RH.DoorCascade.qHyp ((coshPart g ρ, sinhPart g ρ) : ℝ × ℝ) :=
  (qHyp_real _ _).symm

/-- The ghost coordinate vanishes where the helicity does: if `helicity ρ = 0` (`ρ` on the critical line, or real),
then `sinhPart g ρ = 0`. Part of the host read against the Riemann hypothesis, on the ghost-parity route. -/
theorem sinhPart_eq_zero_of_helicity (g : ℝ → ℝ) {ρ : ℂ} (h : RH.Helicity.helicity ρ = 0) :
    sinhPart g ρ = 0 := by
  unfold RH.Helicity.helicity at h
  unfold sinhPart
  rcases mul_eq_zero.mp h with h | h
  · have h' : ρ.re - 1 / 2 = 0 := h
    simp_rw [h', zero_mul, Real.sinh_zero, zero_mul, mul_zero, MeasureTheory.integral_zero]
  · simp [h]

/-- The photon pair: the reflection sends `1` to `0`. Part of the host read against the Riemann hypothesis, on the
ghost-parity route. -/
theorem reflect_one : RH.Thesis.Reflection.reflect 1 = 0 := by
  simp [RH.Thesis.Reflection.reflect]

/-- The ghost coordinate of a window at `1` vanishes: `sinhPart g 1 = 0`. Part of the host read against the Riemann
hypothesis, on the ghost-parity route. -/
theorem sinhPart_one (g : ℝ → ℝ) : sinhPart g 1 = 0 := by
  unfold sinhPart; simp

/-- A window's even coordinate at `1` is its pole moment: `coshPart g 1 = poleMoment g`. Part of the host read against
the Riemann hypothesis, on the ghost-parity route. -/
theorem coshPart_one {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : coshPart g 1 = poleMoment g := by
  have h1 : ∫ t, g t * Real.exp (t / 2) = ∫ t, g t * Real.exp (-t / 2) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun t => g t * Real.exp (t / 2)) MeasureTheory.volume]
    congr 1; funext t; rw [hg.even, neg_div]
  have hc : ∀ t, g t * (Real.cosh (((1 : ℂ).re - 1 / 2) * t) * Real.cos ((1 : ℂ).im * t)) =
      (g t * Real.exp (t / 2) + g t * Real.exp (-t / 2)) / 2 := by
    intro t; simp only [Complex.one_re, Complex.one_im, zero_mul, Real.cos_zero, mul_one, Real.cosh_eq]; ring_nf
  unfold coshPart poleMoment
  simp_rw [hc]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_add (window_integrable_mul hg (by fun_prop))
    (window_integrable_mul hg (by fun_prop)), h1]
  ring

/-- A window's full coordinate at `1` is its pole moment: `windowVector g 1 = poleMoment g`. Part of the host read
against the Riemann hypothesis, on the ghost-parity route. -/
theorem windowVector_one {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : windowVector g 1 = (poleMoment g : ℂ) := by
  unfold windowVector; rw [coshPart_one hg, sinhPart_one]; simp

/-- The Gupta–Bleuler gauge condition is the vanishing of the photon coordinate: for a window `g`, `poleMoment g = 0`
if and only if the window's coordinate at `1`, of the reflection pair `{0, 1}`, is `0`. Part of the host read against
the Riemann hypothesis, on the ghost-parity route. -/
theorem poleMoment_eq_zero_iff {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : poleMoment g = 0 ↔ windowVector g 1 = 0 := by
  rw [windowVector_one hg]; exact_mod_cast Iff.rfl

/-- Gupta–Bleuler physical positivity is the zero-side Krein square: at a level `x > 1`, `PhysicalPositive x` holds if
and only if, for every window `g` at level `x` with `poleMoment g = 0`, the sum over the zeros on the critical line of
`m_ρ · cosTransform g (Im ρ) ^ 2` plus the sum over the off-line zeros of `m_ρ · qHyp (coshPart g ρ, sinhPart g ρ)` is
nonnegative. Part of the host read against the Riemann hypothesis, on the ghost-parity route. -/
theorem physicalPositive_iff_zeroSide {x : ℝ} (hx : 1 < x) :
    RH.Paths.Krein.PhysicalPositive x ↔ ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      0 ≤ (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform g u.val.im ^ 2)
        + ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else
            (xiDivisor u.val : ℝ) * RH.DoorCascade.qHyp ((coshPart g u.val, sinhPart g u.val) : ℝ × ℝ) := by
  unfold RH.Paths.Krein.PhysicalPositive
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun _ => ?_
  rw [weilForm_eq_onLine_add_offLine hx hg, offLineSum_eq hg]
  simp only [qHyp_real]
  exact Iff.rfl

end RH.GhostParity

#print axioms RH.GhostParity.theta_even_of_fourier_eq
#print axioms RH.GhostParity.theta_odd_of_fourier_eq_neg
#print axioms RH.GhostParity.ZeroHost.krein_kappa_self
#print axioms RH.GhostParity.ZeroHost.krein_conj_symm
#print axioms RH.GhostParity.ZeroHost.krein_D
#print axioms RH.GhostParity.ZeroHost.krein_null_of_eigen
#print axioms RH.GhostParity.ZeroHost.krein_self_of_isReal
#print axioms RH.GhostParity.ZeroHost.krein_ghost_self
#print axioms RH.GhostParity.ZeroHost.krein_even_ghost
#print axioms RH.GhostParity.ZeroHost.weakGhost_nonneg
#print axioms RH.GhostParity.coshPart_reflect
#print axioms RH.GhostParity.sinhPart_reflect
#print axioms RH.GhostParity.window_vector_reflect
#print axioms RH.GhostParity.re_sq_window_vector
#print axioms RH.GhostParity.poisson_dilate
#print axioms RH.GhostParity.theta_fourier
#print axioms RH.GhostParity.theta_fourier_fourier
#print axioms RH.GhostParity.sinhPart_reflect'
#print axioms RH.GhostParity.windowVector_reflect'
#print axioms RH.GhostParity.rh_iff_ghost_free
#print axioms RH.GhostParity.qHyp_real
#print axioms RH.GhostParity.payment_eq_qHyp
#print axioms RH.GhostParity.sinhPart_eq_zero_of_helicity
#print axioms RH.GhostParity.reflect_one
#print axioms RH.GhostParity.sinhPart_one
#print axioms RH.GhostParity.coshPart_one
#print axioms RH.GhostParity.windowVector_one
#print axioms RH.GhostParity.poleMoment_eq_zero_iff
#print axioms RH.GhostParity.physicalPositive_iff_zeroSide
