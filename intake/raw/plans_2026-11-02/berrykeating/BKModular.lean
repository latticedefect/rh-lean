import Mathlib
import Vendor.Nov01.Throat

/-!
# Berry–Keating on the modular geodesic: `S` is the Fricke reflection (2026-11-02)
Tom: "yes deploy the fricke geodesic one".

Context. Hartnoll–Yang's BKL billiard is half the `SL₂(ℤ)` fundamental domain; the Riemann zeros are an absorption
spectrum of the dilatation operator. `BKBoundary.lean` has the Fricke reflection `(R f)(u) = u⁻¹ f(u⁻¹)`, `R U_x = U_{−x} R`,
the log chart `φ_f(v) = e^{v/2} f(eᵛ)` and the sector/Dirichlet/Neumann data at `u = 1`; `BKTheta.lean` has the zeros in the
strip as the vanishing of the Mellin spectrum of the periodized ground state. This file puts the first on Mathlib's
upper half-plane. Mathlib (`UpperHalfPlane`, `ModularGroup.S`, `ModularGroup.fd`, `jacobiTheta_S_smul`) + the sealed throat
(`xi`, `dilate`), pure trio. The definitions and lemmas needed from `BKBoundary`/`BKTheta` are copied (intake files are not importable).

## Proved

**A. The imaginary axis is a geodesic and the dilation is translation along it.**
* `axisPt v = i eᵛ`; `axisPt_isometry` (`v ↦ i eᵛ` is an isometric embedding `ℝ → ℍ`), `dist_axisPt` (`d = |v − w|`),
  `range_axisPt` (its image is exactly `{Re τ = 0}`), `dist_iy_dilate` (`d(i y, i eˣ y) = |x|`);
* `diagMat x = diag(e^{x/2}, e^{−x/2}) ∈ SL₂(ℝ)`: `diagMat_add` (one-parameter subgroup), `diagMat_smul_coe`
  (it acts as `z ↦ eˣ z`), `diagMat_smul_axisPt` (`D_x · i eᵛ = i e^{v+x}`), `diagMat_isometry`,
  `dilation_is_geodesic_translation`.

**B. `S` on the axis.**
* `S_smul_axisPt` (`S · i eᵛ = i e^{−v}`, i.e. `i y ↦ i/y`, `v ↦ −v`), `S_smul_iy`, `S_smul_I` (`S` fixes `i`),
  `S_smul_axisPt_eq_self_iff` (on the axis, only `i`), `stabilizer_I'` (Mathlib's `{±1, ±S}`);
* `S_smul_diagMat_smul` (`S D_x = D_{−x} S`, as maps of `ℍ`, every `z`) and `Sr_conj_diagMat` (`S D_x S⁻¹ = D_{−x}` in `SL₂(ℝ)`):
  the exact analogue of `R U_x = U_{−x} R`.

**C. The dictionary** (`fricke_dictionary`): in the chart `v = log u` of the point `i eᵛ`: `U_x ↔ D_x`
(`logChart_dilate`), `R ↔ S` (`logChart (R f) v = logChart f (log Im(S · i eᵛ))`), `R U_x = U_{−x} R ↔ S D_x = D_{−x} S`,
and the chart origin `u = 1` is the `S`-fixed point `i`. The weight factor is the automorphy factor of `S`:
`fricke_eq_slash` (`(R f)(u) = |j(S, i u)|⁻¹ f(Im(S · i u))`, `j(S, z) = z`). Sectors: `throatOf F` (restriction to the
geodesic, weight `u^{−1/2}`) has `logChart_throatOf` (`φ = F ∘ axisPt`), `isEven_throatOf` / `isOdd_throatOf`
(`S`-even/odd `F` give the Fricke-even/odd sector), `dirichlet_at_I` (`S`-odd ⇒ `F(i) = 0`), `neumann_at_I`
(`S`-even ⇒ `d/dv F(i eᵛ)|₀ = 0`).

**D. The theta link** (`jacobiTheta_S_smul` IS the Fricke evenness of the ground state).
* `evenKernel_axis` (`ϑ(eᵛ) = θ(i eᵛ)`), `jacobiTheta_axis_inv` (`θ(i e^{−v}) = e^{v/2} θ(i eᵛ)`, i.e. `θ(i/y) = √y θ(iy)`),
  `evenKernel_inv_of_S` (`ϑ(1/t) = √t ϑ(t)`, derived from `jacobiTheta_S_smul`, not from Mathlib's `evenKernel_functional_equation`);
* `groundZ u = (2^{1/4}/2) ϑ(u²) = ½ ∑_{n∈ℤ} ξ(n u)`: `groundZ_fricke` / `groundZ_isEven` (exactly Fricke-even),
  `groundZ_eq_theta`;
* `periodized_fricke`: `R P = P + (2^{1/4}/2)(1 − u⁻¹)` (even up to the constant and pole term, exact form);
  `periodizedReg_isEven`: **the regularised state `P_reg = P − 2^{1/4}/(2u)` of `BKTheta` is exactly Fricke-even** (no defect);
  `logChart_periodizedReg_even`;
* `mellin_fricke` (`𝓜(R f)(s) = 𝓜 f(1 − s)`, any `f`, any `s`) and `mellin_periodizedReg_symm`
  (`𝓜 P_reg (s) = 𝓜 P_reg (1 − s)`: the Fricke evenness is the `s ↔ 1−s` symmetry of the Mellin spectrum).

**E. The half-billiard and its walls** (`ModularGroup.fd`).
* `axisPt_mem_fd_iff` (`i eᵛ ∈ 𝒟 ↔ v ≥ 0`: the axis meets `𝒟` in the ray `{i y : y ≥ 1}`), `S_smul_axisPt_mem_fd_iff`,
  `axis_fd_corner_iff` (`i eᵛ ∈ 𝒟` and `S · i eᵛ ∈ 𝒟` iff `v = 0`), `norm_axisPt_eq_one_iff` (the unit arc `|τ| = 1`
  meets the axis only at `i`);
* `reflect` (`σ τ = −τ̄`, the reflection in the axis): `reflect_isometry`, `reflect_eq_self_iff` (fixed set = the axis),
  `reflect_S` (`σ` and `S` commute), `dirichlet_on_axis` (`σ`-odd ⇒ `F` vanishes on the whole axis).

**F. The two corners** (stabiliser facts from Mathlib's `ModularGroup` API; coordinator's optional extra).
* `S_sq` (`S² = −1`), `coe_ST` (`S T = [[0,−1],[1,1]]`), `ST_cube` (`(S T)³ = −1`), `ST_sq` (`(S T)² = T⁻¹ S`), `ST_pow_four`,
  `ST_pow_five`, `S_pow_three`; `orderOf_S : orderOf S = 4`, `orderOf_ST : orderOf (S T) = 6` in `SL₂(ℤ)`;
* `stabilizer_I_eq_pow`: `g • i = i ↔ ∃ k < 4, g = S^k` (so the stabiliser of `τ = i` is `⟨S⟩`, order 4);
  `stabilizer_rho_eq_pow`: `g • ρ = ρ ↔ ∃ k < 6, g = (S T)^k` (the stabiliser of `τ = ρ = e^{2πi/3}` is `⟨S T⟩`, order 6);
  these are Mathlib's `stabilizer_I` / `stabilizer_ρ` re-expressed as cyclic groups; `S_smul_I`, `ST_smul_rho` are the fixed points;
* in `PSL₂(ℤ)` (the action on `ℍ`): `S_sq_smul` and `S_smul_ne` (`S` acts with order exactly 2), `ST_cube_smul` and
  `ST_smul_ne_I` (`S T` and `(S T)²` both move `i`, so `S T` acts with order exactly 3). No `PSL₂` type is used; orders are
  stated as actions on `ℍ`.

**Dictionary to the sealed finite-place CM points (a note, not a theorem here).** The corners of Hartnoll–Yang's billiard
are `τ = i` (`j = 1728`, stabiliser `⟨S⟩ ≅ ℤ/4`, `ℤ/2` in `PSL₂`) and `τ = ρ` (`j = 0`, stabiliser `⟨S T⟩ ≅ ℤ/6`, `ℤ/3`
in `PSL₂`). On the finite side these match the CM points with `|Aut| = 4, 6`, in `Theorems/Thm_RH_Thesis_Ricci_CMOrders_*`
(`jA_mem_Lam0`, `jA_normalizes`, `jB_mem_Lam1`, `jB_normalizes`, `isOrder_Lam0`, `isOrder_Lam1`) and `ssJ_zero`/`ssJ_eleven`
(Brandt167Isogeny). What is NOT checked: those sealed statements say `jA ∈ Λ₀`, `jB ∈ Λ₁`, and that each normalises its order
(the docstring there calls `Λ₀` the hexagonal and `Λ₁` the square order); they do not state the multiplicative order of
`jA`/`jB`, and the labelling `jA ↔ j = 1728`, `jB ↔ j = 0` (versus `Λ₀` "hexagonal", which would suggest `j = 0`) has to be
read off the intake `CMOrders.lean` before it is asserted. The archimedean (Mathlib) and finite-place (sealed) halves are
not connected by any Lean statement; Mathlib has no automorphism group of an elliptic curve or `j`-invariant of a quaternion order.

## Straight note
* **Two different reflections.** The Fricke reflection `R` is `S`, which fixes only the POINT `τ = i`. So the `S`-odd sector
  gives Dirichlet at that point (`dirichlet_at_I`), not on a wall. Hartnoll–Yang's Dirichlet WALL (odd Maass forms vanish on
  the whole ray `Re τ = 0`, `y ≥ 1`) comes from the other reflection `σ τ = −τ̄`, which fixes the axis pointwise
  (`dirichlet_on_axis`). The two commute; the half-billiard is the quotient by both. What the BK throat sees (`S`, `R`) is the
  point `u = 1` on the wall that `σ` makes; the log chart `v` is the coordinate along that wall.
* **What Mathlib does not have**: Maass forms, the hyperbolic Laplacian, non-holomorphic Eisenstein series, the Selberg
  trace formula. So the absorption spectrum stays in Mellin form: the zeros in the strip are the vanishing of
  `𝓜 P_reg(s)` (`BKTheta.riemannZeta_eq_zero_iff_mellin_periodizedReg`, not re-proved here), and `P_reg` is Fricke-even
  (this file). No operator, no spectral theorem, no Hartnoll–Yang odd Maass sector is formalised.
* `fricke_dictionary` identifies the BK dilation with the geodesic flow in the log chart; it does not identify the
  operator `H = −iA` with any Laplace-type operator on `ℍ`, and the hyperbolic Laplacian restricted to the axis is
  not `H` (it is second order).
-/

namespace RH.Plans.BerryKeating.Modular

open Real MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups

/-! ## Part A. The imaginary axis is a geodesic, and the dilation is translation along it -/

/-- The point `i·y` of the imaginary axis (`y > 0`). -/
noncomputable def iy (y : ℝ) (hy : 0 < y) : ℍ := UpperHalfPlane.mk ⟨0, y⟩ hy

/-- The point `i·eᵛ` of the imaginary axis, in the log chart `v = log y`. -/
noncomputable def axisPt (v : ℝ) : ℍ := iy (exp v) (exp_pos v)

/-- The complex coordinate of `axisPt v` is `i·eᵛ`. -/
theorem coe_axisPt (v : ℝ) : (axisPt v : ℂ) = Complex.I * (exp v : ℝ) := by
  apply Complex.ext <;> simp [axisPt, iy, -Complex.ofReal_exp]

/-- The real part of `axisPt v` is `0`. -/
@[simp] theorem axisPt_re (v : ℝ) : (axisPt v).re = 0 := by
  simp [axisPt, iy]

/-- The imaginary part of `axisPt v` is `eᵛ`. -/
@[simp] theorem axisPt_im (v : ℝ) : (axisPt v).im = exp v := by
  simp [axisPt, iy]

/-- `axisPt 0 = i`, the Fricke point `u = 1`. -/
theorem axisPt_zero : axisPt 0 = UpperHalfPlane.I := by
  ext; simp [coe_axisPt]

/-- The axis is a geodesic: `v ↦ i eᵛ` is an isometric embedding of `ℝ` into `ℍ`. -/
theorem axisPt_isometry : Isometry axisPt :=
  isometry_vertical_line 0

/-- Hyperbolic distance along the axis is the log-chart distance: `d(i eᵛ, i eʷ) = |v − w|`. -/
theorem dist_axisPt (v w : ℝ) : dist (axisPt v) (axisPt w) = |v - w| := by
  rw [axisPt_isometry.dist_eq, Real.dist_eq]

/-- The image of the geodesic embedding is exactly the imaginary axis `{Re τ = 0}`. -/
theorem range_axisPt : Set.range axisPt = {z : ℍ | z.re = 0} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩; simp
  · intro hz
    refine ⟨Real.log z.im, ?_⟩
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simpa [coe_axisPt] using hz.symm
    · simp [coe_axisPt, exp_log z.im_pos]

/-- On the imaginary axis the dilation `y ↦ eˣ y` is a translation: `dist(i y, i eˣ y) = |x|`. -/
theorem dist_iy_dilate (y : ℝ) (hy : 0 < y) (x : ℝ) :
    dist (iy y hy) (iy (exp x * y) (by positivity)) = |x| := by
  rw [dist_of_re_eq (by simp [iy])]
  simp [iy, Real.log_mul (exp_pos x).ne' hy.ne']

/-- The one-parameter hyperbolic subgroup `D_x = diag(e^{x/2}, e^{-x/2}) ∈ SL₂(ℝ)`. -/
noncomputable def diagMat (x : ℝ) : SL(2, ℝ) :=
  ⟨!![exp (x / 2), 0; 0, exp (-(x / 2))], by
    simp [Matrix.det_fin_two, ← exp_add]⟩

/-- `D_0 = 1`. -/
theorem diagMat_zero : diagMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagMat]

/-- `D_{x+y} = D_x D_y`: a one-parameter subgroup of `SL₂(ℝ)`. -/
theorem diagMat_add (x y : ℝ) : diagMat (x + y) = diagMat x * diagMat y := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, add_div, ← exp_add, add_comm]

/-- `D_x⁻¹ = D_{−x}`. -/
theorem diagMat_neg (x : ℝ) : (diagMat x)⁻¹ = diagMat (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← diagMat_add]; simp [diagMat_zero]

/-- `D_x` acts on `ℍ` as `z ↦ eˣ z`. -/
theorem diagMat_smul_coe (x : ℝ) (z : ℍ) : ((diagMat x • z : ℍ) : ℂ) = (exp x : ℝ) * (z : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [diagMat]
  have h : Complex.exp ((x : ℂ) / 2) / Complex.exp (-((x : ℂ) / 2)) = Complex.exp (x : ℂ) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [mul_div_right_comm, h]

/-- **Dilation = translation along the geodesic**: `D_x` sends `i eᵛ` to `i e^{v+x}`. -/
theorem diagMat_smul_axisPt (x v : ℝ) : diagMat x • axisPt v = axisPt (v + x) := by
  apply UpperHalfPlane.ext
  rw [diagMat_smul_coe, coe_axisPt, coe_axisPt, exp_add]
  push_cast
  ring

/-- `D_x` is an isometry of `ℍ` (Mathlib: `SL(2, ℝ)` acts isometrically). -/
theorem diagMat_isometry (x : ℝ) : Isometry (fun z : ℍ => diagMat x • z) :=
  isometry_smul ℍ (diagMat x)

/-- **Target 1, combined**: the dilation `iy ↦ i eˣ y` is the action of `diag(e^{x/2}, e^{-x/2})`,
an isometry of `ℍ`, and moves every point of the axis by hyperbolic distance exactly `|x|`. -/
theorem dilation_is_geodesic_translation (x : ℝ) (y : ℝ) (hy : 0 < y) :
    diagMat x • iy y hy = iy (exp x * y) (by positivity) ∧ dist (iy y hy) (diagMat x • iy y hy) = |x| := by
  have h : diagMat x • iy y hy = iy (exp x * y) (by positivity) := by
    apply UpperHalfPlane.ext
    rw [diagMat_smul_coe]
    apply Complex.ext <;> simp [iy, -Complex.ofReal_exp]
  exact ⟨h, by rw [h]; exact dist_iy_dilate y hy x⟩

/-! ## Part B. `S` is the Fricke reflection on the axis -/

/-- `S = [[0,-1],[1,0]]` as an element of `SL₂(ℝ)`. -/
def Sr : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The real matrix `Sr` acts on `ℍ` as Mathlib's `ModularGroup.S`. -/
theorem Sr_smul (z : ℍ) : Sr • z = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply (R := ℤ)]
  simp [Sr, ModularGroup.S]

/-- **`S` acts on the imaginary axis as `i y ↦ i / y`, i.e. `v ↦ −v` in the log chart.** -/
theorem S_smul_axisPt (v : ℝ) : ModularGroup.S • axisPt v = axisPt (-v) := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul, coe_mk, coe_axisPt, coe_axisPt]
  have h : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (exp_pos v).ne'
  rw [exp_neg]
  push_cast
  field_simp
  simp

/-- `S` in the `y`-coordinate: `i y ↦ i / y`. -/
theorem S_smul_iy (y : ℝ) (hy : 0 < y) : ModularGroup.S • iy y hy = iy y⁻¹ (inv_pos.mpr hy) := by
  have h : iy y hy = axisPt (Real.log y) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [coe_axisPt, exp_log hy, iy]
  have h2 : iy y⁻¹ (inv_pos.mpr hy) = axisPt (-Real.log y) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [coe_axisPt, exp_neg, exp_log hy, iy]
  rw [h, h2, S_smul_axisPt]

/-- **`S` fixes `i`** (the Fricke point `u = 1`, `τ = i`, `j = 1728`). -/
theorem S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  have := S_smul_axisPt 0
  simpa [axisPt_zero] using this

/-- On the axis the fixed points of `S` are exactly `i`: `S • (i eᵛ) = i eᵛ ↔ v = 0`. -/
theorem S_smul_axisPt_eq_self_iff (v : ℝ) : ModularGroup.S • axisPt v = axisPt v ↔ v = 0 := by
  rw [S_smul_axisPt]
  constructor
  · intro h
    have := congrArg UpperHalfPlane.im h
    simp only [axisPt_im, exp_eq_exp] at this
    linarith
  · rintro rfl; simp

/-- The full stabiliser of `i` in `SL₂(ℤ)` is `{±1, ±S}` (Mathlib's `stabilizer_I`, re-exported). -/
theorem stabilizer_I' (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g ∈ ({1, -1, ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)) :=
  ModularGroup.stabilizer_I

/-- **`S D_x S⁻¹ = D_{−x}` (action form)**, on every point of `ℍ`: `S` inverts the dilation flow. -/
theorem S_smul_diagMat_smul (x : ℝ) (z : ℍ) :
    ModularGroup.S • (diagMat x • z) = diagMat (-x) • (ModularGroup.S • z) := by
  apply UpperHalfPlane.ext
  simp only [modular_S_smul, coe_mk, diagMat_smul_coe]
  have h : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (exp_pos x).ne'
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  rw [exp_neg]
  push_cast
  field_simp

/-- **`S D_x S⁻¹ = D_{−x}` (matrix form in `SL₂(ℝ)`)** — the exact analogue of `R U_x = U_{−x} R`
in `BKBoundary.lean`. -/
theorem Sr_conj_diagMat (x : ℝ) : Sr * diagMat x * Sr⁻¹ = diagMat (-x) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Sr, diagMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-! ## Part C. The dictionary: Fricke reflection `R` = `S` restricted to the axis -/

/-- The Fricke reflection `(R f)(u) = u⁻¹ f(u⁻¹)` of `BKBoundary.lean` (copied). -/
noncomputable def fricke (f : ℝ → ℝ) (u : ℝ) : ℝ := u⁻¹ * f u⁻¹

/-- The log chart `φ_f(v) = e^{v/2} f(eᵛ)` of `BKBoundary.lean` (copied). -/
noncomputable def logChart (f : ℝ → ℝ) (v : ℝ) : ℝ := exp (v / 2) * f (exp v)

/-- In the chart the Fricke reflection is the reflection of the line (`BKBoundary.logChart_fricke`). -/
theorem logChart_fricke (f : ℝ → ℝ) (v : ℝ) : logChart (fricke f) v = logChart f (-v) := by
  have h1 : exp (v / 2) * (exp v)⁻¹ = exp (-v / 2) := by
    rw [← exp_neg, ← exp_add]; congr 1; ring
  simp only [logChart, fricke, exp_neg]
  rw [← mul_assoc, h1, ← exp_neg]

/-- Even sector `R f = f` (copied from `BKBoundary.lean`). -/
def IsEven (f : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → fricke f u = f u

/-- Odd sector `R f = −f` (copied from `BKBoundary.lean`). -/
def IsOdd (f : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → fricke f u = -f u

/-- Even sector `⟺` parity of the log chart (copied from `BKBoundary.lean`). -/
theorem isEven_iff_logChart {f : ℝ → ℝ} : IsEven f ↔ ∀ v, logChart f (-v) = logChart f v := by
  constructor
  · intro h v
    rw [← logChart_fricke]
    simp only [logChart, h (exp v) (exp_pos v)]
  · intro h u hu
    have := h (log u)
    rw [← logChart_fricke] at this
    simp only [logChart, exp_log hu] at this
    exact mul_left_cancel₀ (exp_pos _).ne' this

/-- Odd sector `⟺` oddness of the log chart (copied from `BKBoundary.lean`). -/
theorem isOdd_iff_logChart {f : ℝ → ℝ} : IsOdd f ↔ ∀ v, logChart f (-v) = -logChart f v := by
  constructor
  · intro h v
    rw [← logChart_fricke]
    simp only [logChart, h (exp v) (exp_pos v)]; ring
  · intro h u hu
    have := h (log u)
    rw [← logChart_fricke] at this
    simp only [logChart, exp_log hu] at this
    have h3 : exp (log u / 2) * fricke f u = exp (log u / 2) * (-f u) := by rw [this]; ring
    exact mul_left_cancel₀ (exp_pos _).ne' h3

/-- The throat function attached to a function `F` on `ℍ`: the restriction to the geodesic, normalised
by the weight `u^{-1/2}` (so that its log chart is exactly `F` along the axis). -/
noncomputable def throatOf (F : ℍ → ℝ) (u : ℝ) : ℝ := u ^ (-(1 / 2 : ℝ)) * F (axisPt (Real.log u))

/-- **The log chart of the throat IS the restriction to the geodesic:** `φ_{throatOf F}(v) = F(i eᵛ)`. -/
theorem logChart_throatOf (F : ℍ → ℝ) (v : ℝ) : logChart (throatOf F) v = F (axisPt v) := by
  simp only [logChart, throatOf, log_exp]
  rw [← exp_mul, ← mul_assoc, ← exp_add]
  have : v / 2 + v * -(1 / 2) = 0 := by ring
  rw [this, exp_zero, one_mul]

/-- **Sectors.** If `F : ℍ → ℝ` is `S`-even, its throat function lies in the Fricke-even sector. -/
theorem isEven_throatOf {F : ℍ → ℝ} (hF : ∀ z, F (ModularGroup.S • z) = F z) :
    IsEven (throatOf F) := by
  rw [isEven_iff_logChart]
  intro v
  rw [logChart_throatOf, logChart_throatOf, ← S_smul_axisPt, hF]

/-- **Sectors.** If `F : ℍ → ℝ` is `S`-odd, its throat function lies in the Fricke-odd sector. -/
theorem isOdd_throatOf {F : ℍ → ℝ} (hF : ∀ z, F (ModularGroup.S • z) = -F z) :
    IsOdd (throatOf F) := by
  rw [isOdd_iff_logChart]
  intro v
  rw [logChart_throatOf, logChart_throatOf, ← S_smul_axisPt, hF]

/-- **Dirichlet at the `S`-fixed point.** An `S`-odd function on `ℍ` vanishes at `i`. -/
theorem dirichlet_at_I {F : ℍ → ℝ} (hF : ∀ z, F (ModularGroup.S • z) = -F z) :
    F UpperHalfPlane.I = 0 := by
  have h := hF UpperHalfPlane.I
  rw [S_smul_I] at h
  linarith

/-- **Neumann along the axis at the `S`-fixed point.** If `F` is `S`-even, the derivative of
`v ↦ F(i eᵛ)` at `0` is `0` (no differentiability hypothesis is needed: when the function is not
differentiable, `deriv` is `0` by convention, and otherwise evenness forces it). -/
theorem neumann_at_I {F : ℍ → ℝ} (hF : ∀ z, F (ModularGroup.S • z) = F z) :
    deriv (fun v => F (axisPt v)) 0 = 0 := by
  have hev : (fun v => F (axisPt v)) = fun v => F (axisPt (-v)) := by
    funext v; rw [← S_smul_axisPt, hF]
  have h3 : deriv (fun v => F (axisPt (-v))) 0 = -deriv (fun v => F (axisPt v)) (-0) :=
    deriv_comp_neg (fun v => F (axisPt v)) 0
  rw [← hev] at h3
  simp only [neg_zero] at h3
  linarith

/-- **The weight factor `u⁻¹` of `R` is the (modulus of the) automorphy factor of `S`.**
For `u > 0`, `(R f)(u) = |j(S, i u)|⁻¹ · f(Im(S · i u))` with `j(S, z) = c z + d = z`: the weight-one
modulus slash of `f(Im ·)` by `S` at the point `i u` of the geodesic. -/
theorem fricke_eq_slash (f : ℝ → ℝ) (u : ℝ) (hu : 0 < u) :
    fricke f u = ‖UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) (iy u hu : ℂ)‖⁻¹ *
      f (ModularGroup.S • iy u hu).im := by
  have h1 : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) (iy u hu : ℂ) = (iy u hu : ℂ) :=
    ModularGroup.denom_S (iy u hu)
  have h2 : ‖(iy u hu : ℂ)‖ = u := by simp [iy, Complex.norm_def, Complex.normSq_apply, Real.sqrt_mul_self hu.le]
  rw [h1, h2, S_smul_iy]
  simp [fricke, iy]

/-! ## Part D. The fundamental domain, the half-billiard and its walls -/

/-- **The axis meets the fundamental domain exactly in the ray `{i y : y ≥ 1}`** (`v ≥ 0` in the log chart). -/
theorem axisPt_mem_fd_iff (v : ℝ) : axisPt v ∈ ModularGroup.fd ↔ 0 ≤ v := by
  have h : Complex.normSq (axisPt v : ℂ) = exp v ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, axisPt_re, axisPt_im]; ring
  show (1 ≤ Complex.normSq (axisPt v : ℂ) ∧ |(axisPt v).re| ≤ (1 : ℝ) / 2) ↔ 0 ≤ v
  simp only [h, axisPt_re, abs_zero]
  constructor
  · rintro ⟨h1, -⟩
    by_contra hv
    have : exp v < 1 := by simpa using Real.exp_lt_exp.2 (not_le.mp hv)
    nlinarith [exp_pos v]
  · intro hv
    have : 1 ≤ exp v := one_le_exp hv
    refine ⟨by nlinarith, by norm_num⟩

/-- The image `S · (axis ∩ 𝒟)` is the segment `{i y : y ≤ 1}`: `S • (i eᵛ) ∈ 𝒟 ↔ v ≤ 0`. -/
theorem S_smul_axisPt_mem_fd_iff (v : ℝ) : ModularGroup.S • axisPt v ∈ ModularGroup.fd ↔ v ≤ 0 := by
  rw [S_smul_axisPt, axisPt_mem_fd_iff]; constructor <;> intro h <;> linarith

/-- **The Fricke point is the only point of the axis where `𝒟` and `S𝒟` meet:**
`i eᵛ ∈ 𝒟 ∧ S • (i eᵛ) ∈ 𝒟 ↔ v = 0`, i.e. the axis arm of the half-billiard ends at `τ = i`, the
corner where the unit arc `|τ| = 1` crosses `Re τ = 0`. -/
theorem axis_fd_corner_iff (v : ℝ) :
    axisPt v ∈ ModularGroup.fd ∧ ModularGroup.S • axisPt v ∈ ModularGroup.fd ↔ v = 0 := by
  rw [axisPt_mem_fd_iff, S_smul_axisPt_mem_fd_iff]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; simp

/-- The unit arc `|τ| = 1` meets the axis exactly at `i`. -/
theorem norm_axisPt_eq_one_iff (v : ℝ) : ‖(axisPt v : ℂ)‖ = 1 ↔ v = 0 := by
  rw [coe_axisPt, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos v).le,
    Real.exp_eq_one_iff]

/-- The reflection `σ(τ) = −τ̄` of `ℍ` (the reflection in the imaginary axis; Hartnoll–Yang's
half-domain symmetry). -/
noncomputable def reflect (z : ℍ) : ℍ :=
  UpperHalfPlane.mk (-(starRingEnd ℂ) (z : ℂ)) (by simpa using z.im_pos)

/-- The complex coordinate of `σ z` is `−z̄`. -/
theorem coe_reflect (z : ℍ) : (reflect z : ℂ) = -(starRingEnd ℂ) (z : ℂ) := rfl

/-- `σ` is an involution. -/
theorem reflect_reflect (z : ℍ) : reflect (reflect z) = z := by
  apply UpperHalfPlane.ext; simp [coe_reflect]

/-- `σ` is an isometry of the hyperbolic metric. -/
theorem reflect_isometry : Isometry reflect := by
  refine Isometry.of_dist_eq fun z w => ?_
  have him : ∀ z : ℍ, (reflect z).im = z.im := fun z => by
    rw [← UpperHalfPlane.coe_im, ← UpperHalfPlane.coe_im z, coe_reflect]
    simp only [Complex.neg_im, Complex.conj_im, neg_neg]
  simp only [UpperHalfPlane.dist_eq, coe_reflect, him, dist_neg_neg, Complex.dist_conj_conj]

/-- `σ` fixes exactly the imaginary axis. -/
theorem reflect_eq_self_iff (z : ℍ) : reflect z = z ↔ z.re = 0 := by
  constructor
  · intro h
    have := congrArg (fun w : ℍ => (w : ℂ).re) h
    simp [coe_reflect] at this
    linarith
  · intro h
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [coe_reflect, h]

/-- **`σ` and `S` commute**: the two reflections generate the `ℤ/2 × ℤ/2` symmetry of the half-billiard. -/
theorem reflect_S (z : ℍ) : reflect (ModularGroup.S • z) = ModularGroup.S • reflect z := by
  apply UpperHalfPlane.ext
  simp only [coe_reflect, modular_S_smul, coe_mk]
  simp

/-- **Dirichlet on the whole axis for `σ`-odd functions** (this is the Hartnoll–Yang wall:
odd Maass forms vanish on `Re τ = 0`): if `F ∘ σ = −F` then `F(i eᵛ) = 0` for every `v`. -/
theorem dirichlet_on_axis {F : ℍ → ℝ} (hF : ∀ z, F (reflect z) = -F z) (v : ℝ) :
    F (axisPt v) = 0 := by
  have h := hF (axisPt v)
  rw [(reflect_eq_self_iff _).2 (axisPt_re v)] at h
  linarith

/-! ## Part E. The theta link: `jacobiTheta_S_smul` is the Fricke evenness of the ground state -/

/-- Mathlib's even theta kernel on the axis is the Jacobi theta function: `ϑ(eᵛ) = θ(i eᵛ)`. -/
theorem evenKernel_axis (v : ℝ) :
    ((HurwitzZeta.evenKernel 0 (exp v) : ℝ) : ℂ) = jacobiTheta (axisPt v) := by
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  have h := HurwitzZeta.cosKernel_def 0 (exp v)
  rw [h0] at h
  rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, h, jacobiTheta_eq_jacobiTheta₂, coe_axisPt]
  simp

/-- **`jacobiTheta_S_smul` on the geodesic**: `θ(i e^{−v}) = e^{v/2} θ(i eᵛ)`, i.e. `θ(i/y) = √y θ(iy)`.
(`S • (i eᵛ) = i e^{−v}` and the automorphy factor `(−i τ)^{1/2}` at `τ = i eᵛ` is `e^{v/2}`.) -/
theorem jacobiTheta_axis_inv (v : ℝ) :
    jacobiTheta (axisPt (-v)) = ((exp (v / 2) : ℝ) : ℂ) * jacobiTheta (axisPt v) := by
  have h := jacobiTheta_S_smul (axisPt v)
  rw [S_smul_axisPt] at h
  rw [h]
  congr 1
  have : (-Complex.I * (axisPt v : ℂ)) = ((exp v : ℝ) : ℂ) := by
    rw [coe_axisPt]; ring_nf; simp
  rw [this, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (exp_pos v).le, ← Real.exp_mul]
  congr 2; ring

/-- **The theta functional equation, derived from `jacobiTheta_S_smul`:** for `t > 0`,
`ϑ(1/t) = √t · ϑ(t)` with `ϑ = evenKernel 0` (Mathlib's even theta kernel). -/
theorem evenKernel_inv_of_S {t : ℝ} (ht : 0 < t) :
    HurwitzZeta.evenKernel 0 t⁻¹ = t ^ (1 / 2 : ℝ) * HurwitzZeta.evenKernel 0 t := by
  have h := jacobiTheta_axis_inv (Real.log t)
  rw [← evenKernel_axis, ← evenKernel_axis, exp_neg, exp_log ht] at h
  have h2 : ((exp (Real.log t / 2) : ℝ)) = t ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos ht]; congr 1; ring
  rw [h2] at h
  exact_mod_cast h

/-- The `ℤ`-periodized ground state `½ ∑_{n ∈ ℤ} ξ(n u) = 2^{1/4} ϑ(u²) / 2` (with the `n = 0` term). -/
noncomputable def groundZ (u : ℝ) : ℝ := 2 ^ (1 / 4 : ℝ) / 2 * HurwitzZeta.evenKernel 0 (u ^ 2)

/-- **The `ℤ`-periodized ground state is exactly Fricke-even** — this is `jacobiTheta_S_smul`:
`(R groundZ)(u) = groundZ(u)` for `u > 0`. -/
theorem groundZ_fricke {u : ℝ} (hu : 0 < u) : fricke groundZ u = groundZ u := by
  have h := evenKernel_inv_of_S (t := u ^ 2) (by positivity)
  have e1 : (u⁻¹) ^ 2 = (u ^ 2)⁻¹ := by rw [inv_pow]
  have e2 : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  rw [e2] at h
  simp only [fricke, groundZ, e1, h]
  field_simp

/-- The periodized ground state of `BKTheta.lean` (copied): `P(u) = ∑_{n ≥ 1} ξ(n u)`. -/
noncomputable def periodized (u : ℝ) : ℝ := ∑' n : ℕ, RH.Thesis.Throat.xi (((n : ℝ) + 1) * u)

/-- `P(u) = 2^{1/4}(ϑ(u²) − 1)/2` for `u > 0` (copied from `BKTheta.lean`). -/
theorem hasSum_xi_periodized {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => RH.Thesis.Throat.xi (((n : ℝ) + 1) * u))
      (2 ^ (1 / 4 : ℝ) * ((HurwitzZeta.evenKernel 0 (u ^ 2) - 1) / 2)) := by
  have ht : 0 < u ^ 2 := by positivity
  have h := HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0, ← HurwitzZeta.evenKernel_eq_cosKernel_of_zero] at h
  have h2 := (h.div_const 2).mul_left (2 ^ (1 / 4 : ℝ))
  refine h2.congr_fun fun n => ?_
  simp only [RH.Thesis.Throat.xi]
  rw [mul_pow]
  simp
  ring_nf

/-- `P(u) = groundZ(u) − 2^{1/4}/2`: the periodized state is the `ℤ`-periodized one minus the `n = 0` term. -/
theorem periodized_eq_groundZ {u : ℝ} (hu : 0 < u) : periodized u = groundZ u - 2 ^ (1 / 4 : ℝ) / 2 := by
  have h := (hasSum_xi_periodized hu).tsum_eq
  unfold periodized groundZ
  rw [h]; ring

/-- The pole term `2^{1/4}/(2u)` of `P` at `0` (copied). -/
noncomputable def poleTerm (u : ℝ) : ℝ := 2 ^ (1 / 4 : ℝ) / 2 * u⁻¹

/-- The regularised periodized ground state `P(u) − 2^{1/4}/(2u)` (copied). -/
noncomputable def periodizedReg (u : ℝ) : ℝ := periodized u - poleTerm u

/-- **Fricke evenness of the periodized ground state, up to the pole term (exact form):**
`(R P)(u) = P(u) + (2^{1/4}/2)(1 − u⁻¹)`. The defect is the constant `2^{1/4}/2` (the dropped `n = 0`
term) and its image `2^{1/4}/(2u)` (the pole). -/
theorem periodized_fricke {u : ℝ} (hu : 0 < u) :
    fricke periodized u = periodized u + 2 ^ (1 / 4 : ℝ) / 2 * (1 - u⁻¹) := by
  have h1 := groundZ_fricke hu
  have h2 : u⁻¹ ≠ 0 := inv_ne_zero hu.ne'
  simp only [fricke] at h1 ⊢
  rw [periodized_eq_groundZ hu, periodized_eq_groundZ (inv_pos.mpr hu)]
  nlinarith [h1]

/-- **The regularised periodized ground state is exactly Fricke-even** (no defect):
`R P_reg = P_reg`, i.e. `P_reg` lies in the even sector. -/
theorem periodizedReg_isEven : IsEven periodizedReg := by
  intro u hu
  have h1 := groundZ_fricke hu
  have h2 : u⁻¹ ≠ 0 := inv_ne_zero hu.ne'
  simp only [fricke] at h1 ⊢
  simp only [periodizedReg, poleTerm, periodized_eq_groundZ hu, periodized_eq_groundZ (inv_pos.mpr hu),
    inv_inv]
  field_simp
  field_simp at h1
  nlinarith [h1]

/-- The ground state is the Jacobi theta function on the geodesic: `groundZ u = (2^{1/4}/2) · θ(i u²)`,
i.e. at the axis point `axisPt (2 log u)`. -/
theorem groundZ_eq_theta {u : ℝ} (hu : 0 < u) :
    (groundZ u : ℂ) = ((2 ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * jacobiTheta (axisPt (2 * Real.log u)) := by
  have : exp (2 * Real.log u) = u ^ 2 := by
    rw [show 2 * Real.log u = Real.log u * 2 by ring, Real.exp_mul, exp_log hu]; norm_cast
  unfold groundZ
  rw [← this]
  push_cast
  rw [evenKernel_axis]

/-- `groundZ` lies in the Fricke-even sector (`BKBoundary.IsEven`). -/
theorem groundZ_isEven : IsEven groundZ := fun _ hu => groundZ_fricke hu

/-- In the log chart the regularised ground state is an even function of `v` (Neumann at `u = 1`). -/
theorem logChart_periodizedReg_even (v : ℝ) :
    logChart periodizedReg (-v) = logChart periodizedReg v :=
  isEven_iff_logChart.1 periodizedReg_isEven v

/-- **Fricke reflection ↔ the Mellin symmetry `s ↦ 1 − s`** (any complex-valued `f`, any `s`; no
convergence hypothesis, since the change of variables `w = 1/u` is an identity of Bochner integrals). -/
theorem mellin_fricke (f : ℝ → ℂ) (s : ℂ) :
    mellin (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * f t⁻¹) s = mellin f (1 - s) := by
  have h : (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * f t⁻¹) =
      fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • (fun t : ℝ => f t⁻¹) t := by
    funext t
    simp [Complex.cpow_neg_one]
  rw [h, mellin_cpow_smul, mellin_comp_inv]
  congr 1; ring

/-- **The Mellin spectrum of the regularised periodized ground state is symmetric under `s ↦ 1 − s`**,
because the state is Fricke-even (equivalently, `Λ(s) = Λ(1−s)` in the strip, via `BKTheta.lean`). -/
theorem mellin_periodizedReg_symm (s : ℂ) :
    mellin (fun u => ((periodizedReg u : ℝ) : ℂ)) s = mellin (fun u => ((periodizedReg u : ℝ) : ℂ)) (1 - s) := by
  rw [← mellin_fricke]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu' : 0 < u := hu
  have := periodizedReg_isEven u hu'
  simp only [fricke] at this
  simp only [smul_eq_mul]
  rw [← this]
  push_cast
  rfl

/-! ## Part F. The dictionary theorem (Part A–C assembled) -/

/-- The log-coordinate of a point of `ℍ` along the geodesic direction: `log Im z`. -/
noncomputable def axisCoord (z : ℍ) : ℝ := Real.log z.im

/-- `axisCoord` inverts `axisPt`. -/
@[simp] theorem axisCoord_axisPt (v : ℝ) : axisCoord (axisPt v) = v := by
  simp [axisCoord]

/-- `R U_x = U_{−x} R` (`BKBoundary.fricke_dilate`, copied) for the throat flow
`(U_x f)(u) = e^{x/2} f(eˣ u)`. -/
theorem fricke_dilate (x : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fricke (RH.Thesis.Throat.dilate x f) u = RH.Thesis.Throat.dilate (-x) (fricke f) u := by
  have h1 : (exp (-x) * u)⁻¹ = exp x * u⁻¹ := by rw [mul_inv, ← exp_neg, neg_neg]
  have h2 : exp (-x / 2) * exp x = exp (x / 2) := by rw [← exp_add]; congr 1; ring
  simp only [fricke, RH.Thesis.Throat.dilate, h1]
  calc u⁻¹ * (exp (x / 2) * f (exp x * u⁻¹))
      = (exp (-x / 2) * exp x) * (u⁻¹ * f (exp x * u⁻¹)) := by rw [h2]; ring
    _ = _ := by ring

/-- In the log chart the throat flow `U_x` is the translation `v ↦ v + x`. -/
theorem logChart_dilate (x : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    logChart (RH.Thesis.Throat.dilate x f) v = logChart f (v + x) := by
  simp only [logChart, RH.Thesis.Throat.dilate]
  have h1 : exp (v / 2) * exp (x / 2) = exp ((v + x) / 2) := by rw [← exp_add]; congr 1; ring
  have h2 : exp x * exp v = exp (v + x) := by rw [← exp_add]; congr 1; ring
  rw [h2, ← h1]; ring

/-- **Dictionary: BK throat ↔ Hartnoll–Yang modular geodesic.** Under `u = y` (`v = log u` the chart
coordinate, the point `i eᵛ` of the imaginary axis):
1. the throat flow `U_x` is the action of `D_x = diag(e^{x/2}, e^{−x/2})`: the chart value of `U_x f`
   at `v` is the chart value of `f` at the log-height of `D_x · (i eᵛ)`;
2. the Fricke reflection `R` is `S`: the chart value of `R f` at `v` is the chart value of `f` at the
   log-height of `S · (i eᵛ)` (which is `−v`);
3. both are intertwined as in `BKBoundary`: `R U_x = U_{−x} R` on the throat ↔ `S D_x = D_{−x} S` on `ℍ`;
4. `D_x` moves the axis by hyperbolic distance `|x|`, and `S` fixes `i`, the chart origin `u = 1`. -/
theorem fricke_dictionary (f : ℝ → ℝ) (x v : ℝ) :
    logChart (RH.Thesis.Throat.dilate x f) v = logChart f (axisCoord (diagMat x • axisPt v)) ∧
    logChart (fricke f) v = logChart f (axisCoord (ModularGroup.S • axisPt v)) ∧
    (∀ u, fricke (RH.Thesis.Throat.dilate x f) u = RH.Thesis.Throat.dilate (-x) (fricke f) u) ∧
    ModularGroup.S • (diagMat x • axisPt v) = diagMat (-x) • (ModularGroup.S • axisPt v) ∧
    dist (axisPt v) (diagMat x • axisPt v) = |x| ∧
    ModularGroup.S • axisPt 0 = axisPt 0 := by
  refine ⟨?_, ?_, fricke_dilate x f, S_smul_diagMat_smul x _, ?_, ?_⟩
  · rw [diagMat_smul_axisPt, axisCoord_axisPt, logChart_dilate]
  · rw [S_smul_axisPt, axisCoord_axisPt, logChart_fricke]
  · rw [diagMat_smul_axisPt, dist_axisPt]; simp
  · rw [axisPt_zero, S_smul_I]

/-! ## Part G. The two corners: `τ = i` (order 4 / 2) and `τ = ρ` (order 6 / 3) -/

open ModularGroup in
/-- `S² = −1` in `SL₂(ℤ)`. -/
theorem S_sq : ModularGroup.S ^ 2 = -1 := by
  ext i j
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

/-- `−1 ≠ 1` in `SL₂(ℤ)`. -/
theorem neg_one_ne_one' : (-1 : SL(2, ℤ)) ≠ 1 := by
  intro h
  have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  simp at this

/-- The matrix of `S T` is `[[0, −1], [1, 1]]`. -/
theorem coe_ST : ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(S T)³ = −1` in `SL₂(ℤ)`. -/
theorem ST_cube : (ModularGroup.S * ModularGroup.T) ^ 3 = -1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow, coe_ST]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S` has order `4` in `SL₂(ℤ)`. -/
theorem orderOf_S : orderOf ModularGroup.S = 4 := by
  have h4 : ModularGroup.S ^ (2 ^ (1 + 1)) = 1 := by
    rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, S_sq]; simp
  have h2 : ¬ ModularGroup.S ^ (2 ^ 1) = 1 := by
    rw [pow_one, S_sq]; exact neg_one_ne_one'
  simpa using orderOf_eq_prime_pow h2 h4

/-- `S T` has order `6` in `SL₂(ℤ)`. -/
theorem orderOf_ST : orderOf (ModularGroup.S * ModularGroup.T) = 6 := by
  have h6 : (ModularGroup.S * ModularGroup.T) ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by norm_num, pow_mul, ST_cube]; simp
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h6 ?_
  intro p hp hpd
  have : p = 2 ∨ p = 3 := by
    have hp6 : p ∣ 2 * 3 := by simpa using hpd
    rcases (Nat.Prime.dvd_mul hp).1 hp6 with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
    · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
  rcases this with rfl | rfl
  · norm_num; rw [ST_cube]; exact neg_one_ne_one'
  · norm_num
    intro h
    have e : ModularGroup.S * ModularGroup.T = -1 := by
      rw [← ST_cube, pow_succ, h, one_mul]
    have := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) e
    simp only [coe_ST] at this
    simp at this

/-- `(S T)² = T⁻¹ S` in `SL₂(ℤ)`. -/
theorem ST_sq : (ModularGroup.S * ModularGroup.T) ^ 2 = ModularGroup.T⁻¹ * ModularGroup.S := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow, coe_ST, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, ModularGroup.S,
      ModularGroup.T]

/-- `(S T)⁴ = −S T`. -/
theorem ST_pow_four : (ModularGroup.S * ModularGroup.T) ^ 4 = -(ModularGroup.S * ModularGroup.T) := by
  rw [pow_succ, ST_cube]; simp

/-- `(S T)⁵ = −T⁻¹ S`. -/
theorem ST_pow_five : (ModularGroup.S * ModularGroup.T) ^ 5 = -(ModularGroup.T⁻¹ * ModularGroup.S) := by
  rw [pow_succ, ST_pow_four, ← ST_sq, pow_two]; simp

/-- `S³ = −S`. -/
theorem S_pow_three : ModularGroup.S ^ 3 = -ModularGroup.S := by
  rw [pow_succ, S_sq]; simp

/-- **The corner `τ = i`: its stabiliser in `SL₂(ℤ)` is the cyclic group `⟨S⟩ = {1, S, S², S³}` of order 4**
(`S² = −1`; the image in `PSL₂(ℤ)` has order 2). -/
theorem stabilizer_I_eq_pow (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ ∃ k < 4, g = ModularGroup.S ^ k := by
  rw [stabilizer_I']
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, S_sq.symm⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, S_pow_three.symm⟩
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k
    · left; simp
    · right; right; left; simp
    · right; left; exact S_sq
    · right; right; right; exact S_pow_three

/-- **The corner `τ = ρ = e^{2πi/3}`: its stabiliser in `SL₂(ℤ)` is the cyclic group `⟨S T⟩` of order 6**
(`(S T)³ = −1`; the image in `PSL₂(ℤ)` has order 3). -/
theorem stabilizer_rho_eq_pow (g : SL(2, ℤ)) :
    g • UpperHalfPlane.ρ = UpperHalfPlane.ρ ↔ ∃ k < 6, g = (ModularGroup.S * ModularGroup.T) ^ k := by
  rw [ModularGroup.stabilizer_ρ]
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, ST_cube.symm⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨4, by norm_num, ST_pow_four.symm⟩
    · exact ⟨2, by norm_num, ST_sq.symm⟩
    · exact ⟨5, by norm_num, ST_pow_five.symm⟩
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k
    · left; simp
    · right; right; left; simp
    · right; right; right; right; left; exact ST_sq
    · right; left; exact ST_cube
    · right; right; right; left; exact ST_pow_four
    · right; right; right; right; right; exact ST_pow_five

/-- `S` fixes `i` (and `S² = −1` acts trivially on `ℍ`: the image of `⟨S⟩` in `PSL₂(ℤ)` has order 2). -/
theorem S_sq_smul (z : ℍ) : ModularGroup.S ^ 2 • z = z := by
  rw [S_sq, ModularGroup.SL_neg_smul, one_smul]

/-- `S` acts nontrivially on `ℍ` (it moves `i e`). Together with `S_sq_smul`: the image of `S` in
`PSL₂(ℤ)` has order exactly `2`. -/
theorem S_smul_ne : ∃ z : ℍ, ModularGroup.S • z ≠ z :=
  ⟨axisPt 1, fun h => by simpa using (S_smul_axisPt_eq_self_iff 1).1 h⟩

/-- `(S T)` fixes `ρ`. -/
theorem ST_smul_rho : (ModularGroup.S * ModularGroup.T) • UpperHalfPlane.ρ = UpperHalfPlane.ρ :=
  (stabilizer_rho_eq_pow _).2 ⟨1, by norm_num, by simp⟩

/-- `(S T)³ = −1` acts trivially on `ℍ`: the image of `⟨S T⟩` in `PSL₂(ℤ)` has order dividing `3`. -/
theorem ST_cube_smul (z : ℍ) : (ModularGroup.S * ModularGroup.T) ^ 3 • z = z := by
  rw [ST_cube, ModularGroup.SL_neg_smul, one_smul]

/-- `S T` and its square both move `i`, so the image of `S T` in `PSL₂(ℤ)` has order exactly `3`. -/
theorem ST_smul_ne_I : (ModularGroup.S * ModularGroup.T) • UpperHalfPlane.I ≠ UpperHalfPlane.I ∧
    (ModularGroup.S * ModularGroup.T) ^ 2 • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
  have hT : (ModularGroup.T • UpperHalfPlane.I : ℍ) ≠ UpperHalfPlane.I := by
    intro h
    rw [modular_T_smul] at h
    have := congrArg (fun w : ℍ => w.re) h
    simp at this
  constructor
  · intro h
    rw [mul_smul] at h
    have h2 : ModularGroup.S • (ModularGroup.T • UpperHalfPlane.I) = ModularGroup.S • UpperHalfPlane.I := by
      rw [S_smul_I]; exact h
    exact hT (MulAction.injective ModularGroup.S h2)
  · intro h
    rw [ST_sq, mul_smul, S_smul_I, inv_smul_eq_iff] at h
    exact hT h.symm

end RH.Plans.BerryKeating.Modular
