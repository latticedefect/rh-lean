/-
`RH.GhostParity` — hosts for the Weil form in which reflection in the critical line is manifest (Tom: "try building the
host where the reflection is manifest"), after Bateman–Turok's hidden ghost parity (arXiv:2607.00096, as read in the
thesis's note on it).

**The zero-side host.** `ZeroHost ι` is a Krein space on coordinates indexed by zeros. The reflection is a
permutation `σ` of the index, the Krein form is `[u, v] = Σ m_i u_i conj(v_{σ i})`, and the ghost parity is `κ u = u ∘ σ`.
* `krein_kappa_self`: `[u, κu] = Σ m_i |u_i|² ≥ 0`, so κ is a fundamental symmetry. `krein_conj_symm`: the form is
  Hermitian.
* `D u = λ u`, the multiplication by the zeros' spectral parameters (`λ ∘ σ = conj λ`). `krein_D`: D is κ-self-adjoint.
  `krein_null_of_eigen`: an eigenvector of D at a non-real value is null.
* `IsReal u` (`u ∘ σ = conj u`) is what a window's vector satisfies (`window_vector_reflect`). For such `u`,
  `krein_self_of_isReal`: `[u, u] = Σ m (Re u)² − Σ m (Im u)²`. The canonical split is `u = evenPart u + ghostPart u`,
  with `evenPart` κ-even, `ghostPart` κ-odd, the two orthogonal (`krein_even_ghost`), and `[ghostPart u, ghostPart u] =
  −Σ m (Im u)²` (`krein_ghost_self`). `weakGhost_nonneg`: Turok's (8) in the host.
* For `ζ`, the coordinates of a window `g` at a zero `ρ` are `coshPart g ρ + i sinhPart g ρ`. The reflection
  `ρ ↦ 1 − ρ̄` fixes `coshPart` and negates `sinhPart` (`coshPart_reflect`, `sinhPart_reflect`), and the zero's term in
  the sealed explicit formula (`RH.EFBridge.offLineSum_eq`) is `Re u² = coshPart² − sinhPart²` (`re_sq_window_vector`).

**The prime-side host.** Schwartz functions on `ℝ`, with ghost parity the Fourier transform `𝓕`.
* `fourier_dilate`, `poisson_dilate`: `Σ_n f(c n) = c⁻¹ Σ_n 𝓕f(n / c)` (Poisson summation for a dilate).
* `theta f w = e^{w/2} Σ_n f(n e^w)`. `theta_fourier`: `theta (𝓕 f) w = theta f (−w)`: the theta map carries the
  host's `𝓕` to the reflection `w ↦ −w` of the log line. `theta_fourier_fourier`: on the theta image, `𝓕` twice is the
  identity.
* `theta_even_of_fourier_eq`, `theta_odd_of_fourier_eq_neg`: κ-even host vectors (`𝓕 f = f`) give even functions of
  `w`, κ-odd ones odd functions.
-/
import Mathlib
import Vendor.Whole.Nov05.EFBridge

namespace RH.GhostParity

open ComplexConjugate

/-! ## The zero-side host -/

/-- **The zero-side host.** Coordinates indexed by `ι` (the zeros), an involution `σ` of the index (reflection in the
critical line), weights `m ≥ 0` (multiplicities) invariant under `σ`, and spectral parameters `lam` with
`lam (σ i) = conj (lam i)`. On the Weil form's route it is the space in which the ghost parity is manifest. -/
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

/-- The Krein form `[u, v] = Σ m_i u_i conj(v_{σ i})`. -/
noncomputable def krein (u v : ι → ℂ) : ℂ := ∑ i, (Z.m i : ℂ) * u i * conj (v (Z.σ i))

/-- The ghost parity `κ u = u ∘ σ`. -/
def kappa (u : ι → ℂ) : ι → ℂ := fun i => u (Z.σ i)

/-- The generator `D u = lam · u`. -/
def D (u : ι → ℂ) : ι → ℂ := fun i => Z.lam i * u i

/-- `σ` as a permutation. -/
def σPerm : Equiv.Perm ι := Function.Involutive.toPerm Z.σ Z.σσ

theorem σPerm_apply (i : ι) : Z.σPerm i = Z.σ i := rfl

/-- `κ` is an involution. -/
theorem kappa_kappa (u : ι → ℂ) : Z.kappa (Z.kappa u) = u := by
  funext i; simp [kappa, Z.σσ]

/-- `[u, κ v] = Σ m_i u_i conj(v_i)`. -/
theorem krein_kappa (u v : ι → ℂ) : Z.krein u (Z.kappa v) = ∑ i, (Z.m i : ℂ) * u i * conj (v i) := by
  simp [krein, kappa, Z.σσ]

/-- **κ is a fundamental symmetry:** `[u, κu] = Σ m_i |u_i|²`, a nonnegative real. -/
theorem krein_kappa_self (u : ι → ℂ) :
    Z.krein u (Z.kappa u) = ((∑ i, Z.m i * Complex.normSq (u i) : ℝ) : ℂ) := by
  rw [krein_kappa]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Complex.mul_conj]

/-- The κ-norm is nonnegative. -/
theorem kappaNorm_nonneg (u : ι → ℂ) : 0 ≤ ∑ i, Z.m i * Complex.normSq (u i) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Z.m_nonneg i) (Complex.normSq_nonneg _)

/-- The Krein form is Hermitian: `[v, u] = conj [u, v]`. -/
theorem krein_conj_symm (u v : ι → ℂ) : Z.krein v u = conj (Z.krein u v) := by
  unfold krein
  rw [map_sum]
  refine (Fintype.sum_equiv Z.σPerm _ _ fun i => ?_).symm
  simp only [σPerm_apply, Z.σσ, Z.m_σ, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem krein_add_left (u u' v : ι → ℂ) : Z.krein (u + u') v = Z.krein u v + Z.krein u' v := by
  unfold krein; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.add_apply]; ring

theorem krein_add_right (u v v' : ι → ℂ) : Z.krein u (v + v') = Z.krein u v + Z.krein u v' := by
  unfold krein; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.add_apply, map_add]; ring

/-- **The generator is κ-self-adjoint:** `[D u, v] = [u, D v]`. -/
theorem krein_D (u v : ι → ℂ) : Z.krein (Z.D u) v = Z.krein u (Z.D v) := by
  unfold krein D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Z.lam_σ, Complex.conj_conj]; ring

/-- **An eigenvector of `D` at a non-real value is null** (the Krein-space fact behind Turok's null part): if
`D u = μ u` and `Im μ ≠ 0` then `[u, u] = 0`. -/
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

/-- A vector is **real** if `u (σ i) = conj (u i)`: the condition a window's vector satisfies. -/
def IsReal (u : ι → ℂ) : Prop := ∀ i, u (Z.σ i) = conj (u i)

/-- The κ-even part `Re u`. -/
noncomputable def evenPart (u : ι → ℂ) : ι → ℂ := fun i => ((u i).re : ℂ)

/-- The κ-odd (ghost) part `i Im u`. -/
noncomputable def ghostPart (u : ι → ℂ) : ι → ℂ := fun i => ((u i).im : ℂ) * Complex.I

omit [Fintype ι] in
theorem even_add_ghost (u : ι → ℂ) : evenPart u + ghostPart u = u := by
  funext i; simp [evenPart, ghostPart, Complex.re_add_im]

theorem kappa_evenPart {u : ι → ℂ} (hu : Z.IsReal u) : Z.kappa (evenPart u) = evenPart u := by
  funext i; simp [kappa, evenPart, hu i]

theorem kappa_ghostPart {u : ι → ℂ} (hu : Z.IsReal u) : Z.kappa (ghostPart u) = -ghostPart u := by
  funext i; simp [kappa, ghostPart, hu i]

/-- `Σ m (Re u)(Im u) = 0` for a real vector: the pair `i, σ i` cancels. -/
theorem sum_re_im_eq_zero {u : ι → ℂ} (hu : Z.IsReal u) : ∑ i, Z.m i * ((u i).re * (u i).im) = 0 := by
  have h : ∑ i, Z.m i * ((u i).re * (u i).im) = -∑ i, Z.m i * ((u i).re * (u i).im) := by
    conv_lhs => rw [← Fintype.sum_equiv Z.σPerm (fun i => Z.m (Z.σPerm i) * ((u (Z.σPerm i)).re *
      (u (Z.σPerm i)).im)) _ fun _ => rfl]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [σPerm_apply, Z.m_σ, hu i, Complex.conj_re, Complex.conj_im]; ring
  linarith

/-- **The Krein square of a real vector:** `[u, u] = Σ m (Re u)² − Σ m (Im u)²`. -/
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

/-- **The ghost part's Krein square is `−Σ m (Im u)²`.** It is null exactly when `Im u` vanishes wherever `m ≠ 0`. -/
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

/-- **The even and ghost parts are orthogonal** for a real vector. -/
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

/-- **Turok's (8) in the host.** If `u = b + c` with `b` κ-even, `c` null and orthogonal to `b`, then `[u, u]` is
`[b, b] = Σ m |b|²`, a nonnegative real. -/
theorem weakGhost_nonneg {u b c : ι → ℂ} (huc : u = b + c) (hb : Z.kappa b = b)
    (hcc : Z.krein c c = 0) (hbc : Z.krein b c = 0) :
    Z.krein u u = ((∑ i, Z.m i * Complex.normSq (b i) : ℝ) : ℂ) := by
  have hcb : Z.krein c b = 0 := by rw [Z.krein_conj_symm, hbc, map_zero]
  rw [huc, Z.krein_add_left, Z.krein_add_right, Z.krein_add_right, hbc, hcb, hcc]
  have : Z.krein b b = Z.krein b (Z.kappa b) := by rw [hb]
  rw [this, Z.krein_kappa_self]; ring

end ZeroHost

/-! ## The ζ instance of the zero-side coordinates -/

open RH.EFBridge

/-- Reflection in the critical line fixes `coshPart`. -/
theorem coshPart_reflect (g : ℝ → ℝ) (ρ : ℂ) : coshPart g (1 - conj ρ) = coshPart g ρ := by
  unfold coshPart
  congr 1; funext t
  have h1 : (1 - conj ρ).re - 1 / 2 = -(ρ.re - 1 / 2) := by simp; ring
  have h2 : (1 - conj ρ).im = ρ.im := by simp
  rw [h1, h2, neg_mul, Real.cosh_neg]

/-- Reflection in the critical line negates `sinhPart`. -/
theorem sinhPart_reflect (g : ℝ → ℝ) (ρ : ℂ) : sinhPart g (1 - conj ρ) = -sinhPart g ρ := by
  unfold sinhPart
  rw [← MeasureTheory.integral_neg]
  congr 1; funext t
  have h1 : (1 - conj ρ).re - 1 / 2 = -(ρ.re - 1 / 2) := by simp; ring
  have h2 : (1 - conj ρ).im = ρ.im := by simp
  rw [h1, h2, neg_mul, Real.sinh_neg]
  ring

/-- A window's coordinate at a zero: `coshPart g ρ + i · sinhPart g ρ`. -/
noncomputable def windowVector (g : ℝ → ℝ) (ρ : ℂ) : ℂ := (coshPart g ρ : ℂ) + (sinhPart g ρ : ℂ) * Complex.I

/-- **A window's vector is real for the reflection:** its coordinate at `1 − ρ̄` is the conjugate of its coordinate
at `ρ`. -/
theorem window_vector_reflect (g : ℝ → ℝ) (ρ : ℂ) : windowVector g (1 - conj ρ) = conj (windowVector g ρ) := by
  unfold windowVector
  rw [coshPart_reflect, sinhPart_reflect]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- **The zero's term is the coordinate's real square:** `Re (u_ρ²) = coshPart² − sinhPart²`, the payment of an
off-line zero in the sealed `RH.EFBridge.offLineSum_eq`. The ghost coordinate is `sinhPart`. -/
theorem re_sq_window_vector (g : ℝ → ℝ) (ρ : ℂ) :
    (windowVector g ρ ^ 2).re = coshPart g ρ ^ 2 - sinhPart g ρ ^ 2 := by
  unfold windowVector
  simp [sq, Complex.mul_re]

/-! ## The prime-side host: Poisson summation carries `𝓕` to the reflection -/

open FourierTransform
open scoped SchwartzMap

/-- The Fourier transform of a dilate: `𝓕 (f(c ·)) ξ = c⁻¹ 𝓕 f (ξ / c)` for `c > 0`. -/
theorem fourier_dilate (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun t => f (c * t)) ξ = ((c⁻¹ : ℝ) : ℂ) * 𝓕 f (c⁻¹ * ξ) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => Real.fourierChar (-(u * (c⁻¹ * ξ))) • f u) c
  have e : (fun v : ℝ => Real.fourierChar (-(v * ξ)) • f (c * v)) =
      fun v => (fun u : ℝ => Real.fourierChar (-(u * (c⁻¹ * ξ))) • f u) (c * v) := by
    funext v; congr 2; field_simp
  rw [e, h, abs_of_pos (inv_pos.mpr hc), Complex.real_smul]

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

theorem isBigO_rpow_neg_two (f : 𝓢(ℝ, ℂ)) :
    (f : ℝ → ℂ) =O[Filter.cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
  simpa [Real.norm_eq_abs] using f.isBigO_cocompact_rpow (-2)

/-- **Poisson summation for a dilate:** `Σ_n f(c n) = c⁻¹ Σ_n 𝓕f(n / c)` for a Schwartz function and `c > 0`. -/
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

/-- **The theta map** `theta f w = e^{w/2} Σ_{n ∈ ℤ} f(n e^w)`: a function on `ℝ` sent to a function of the log
coordinate. The term `n = 0` is `e^{w/2} f(0)`, the photon. -/
noncomputable def theta (f : ℝ → ℂ) (w : ℝ) : ℂ := (Real.exp (w / 2) : ℂ) * ∑' n : ℤ, f (n * Real.exp w)

/-- **The reflection is manifest in the host:** `theta (𝓕 f) w = theta f (−w)`. The theta map carries the Fourier
transform of the Schwartz space to the reflection `w ↦ −w` of the log line, on which the Weil form's windows live. -/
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

/-- **On the theta image the Fourier transform is an involution:** `theta (𝓕 (𝓕 f)) = theta f`. -/
theorem theta_fourier_fourier (f : 𝓢(ℝ, ℂ)) (w : ℝ) : theta (𝓕 (𝓕 (f : ℝ → ℂ))) w = theta f w := by
  have h := theta_fourier (𝓕 f) w
  rw [SchwartzMap.fourier_coe] at h
  rw [h, theta_fourier f (-w), neg_neg]

/-- **κ-even host vectors give even functions of the log coordinate:** if `𝓕 f = f` then `theta f` is even. The
windows of the Weil form (even) sit in the κ-even part of the host. -/
theorem theta_even_of_fourier_eq (f : 𝓢(ℝ, ℂ)) (hf : 𝓕 (f : ℝ → ℂ) = f) (w : ℝ) : theta f (-w) = theta f w := by
  rw [← theta_fourier f w, hf]

/-- **κ-odd host vectors give odd functions of the log coordinate:** if `𝓕 f = −f` then `theta f` is odd. -/
theorem theta_odd_of_fourier_eq_neg (f : 𝓢(ℝ, ℂ)) (hf : 𝓕 (f : ℝ → ℂ) = -(f : ℝ → ℂ)) (w : ℝ) :
    theta f (-w) = -theta f w := by
  rw [← theta_fourier f w, hf]
  unfold theta
  simp only [Pi.neg_apply, tsum_neg, mul_neg]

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
