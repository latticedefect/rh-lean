import Vendor.Whole.Dec14.CdBalance.CdBalance

/-!
# The archimedean leg from covolumes

`RH.CdBalance.degChangeInf` adds `−(n/2) log c` to the finite change of degree when the form at `∞` on `L'` is scaled by
`c`. This file derives that term from covolumes instead of writing it down:

* **covolume of a real lattice** (`covolume_span`, `covolume_scaleBasis`): the `ℤ`-span of a real basis `w` of `ℝⁿ` has
  covolume `|det w|`, and scaling the basis by `s` multiplies it by `|s|ⁿ`;
* **the `∞` leg is the change of covolume** (`log_covolume_sub_scale`, `degChangeInf_eq_log_covolume`): for real lattices
  `L' ≤ L` and the form on `L'` scaled by `c` (the lattice `√c·L'`), `log covol L − log covol (√c·L')` is the finite change
  `−log [L : L']` plus `−(n/2) log c`. So `degChangeInf` of the modification is the drop in log covolume (the change of
  Arakelov degree `−log covol`);
* **the quaternion lattice at `∞`** (`realEmb`, `sum_sq_realEmb`): for `a, b < 0` the coordinates of `ℍ[ℚ, a, b]` scaled by
  `1, √−a, √−b, √(ab)` embed it in `ℝ⁴` with Euclidean form `nrd`; a lattice `I` with `ℚ`-basis `v` becomes the real
  lattice spanned by `realEmb ∘ v`, of covolume `|det C(v)|·ab` (`covolume_realBasis`, `C` the coordinate matrix);
* **the shift multiplies covolume by `nrd(π)²`** (`coordMatrix_mulRight`, `covolume_realBasis_mulRight`): `C(vπ) = C(v)·Mᵀ`
  with `M` the matrix of `x ↦ xπ`, and `det M = nrd(π)²` (`det_mulRight`);
* **Čerednik–Drinfeld at `∞` from covolumes** (`cd_covolume_balanced_iff`, `cdMod_degChangeInf_eq_covolume`): `√c·(Iπ)` and
  `I` have the same covolume exactly when `c = q⁻¹`, and `degChangeInf (cdMod …) 4 c` is `log covol I − log covol (√c·Iπ)`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra
open scoped Quaternion

namespace RH.CdBalance

section Covolume

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The covolume of the `ℤ`-span of a real basis** `w` of `ℝ^ι` is `|det w|`. -/
theorem covolume_span (w : Module.Basis ι ℝ (ι → ℝ)) :
    ZLattice.covolume (Submodule.span ℤ (Set.range w)) = |(Matrix.of fun i => w i).det| := by
  rw [ZLattice.covolume_eq_det _ (w.restrictScalars ℤ)]
  congr 3
  ext i j
  simp

/-- The basis `s • w` for `s ≠ 0`. -/
def scaleBasis (w : Module.Basis ι ℝ (ι → ℝ)) (s : ℝ) (hs : s ≠ 0) : Module.Basis ι ℝ (ι → ℝ) :=
  w.isUnitSMul (fun _ => isUnit_iff_ne_zero.mpr hs)

omit [Fintype ι] [DecidableEq ι] in
theorem scaleBasis_apply (w : Module.Basis ι ℝ (ι → ℝ)) (s : ℝ) (hs : s ≠ 0) (i : ι) :
    scaleBasis w s hs i = s • w i :=
  Module.Basis.isUnitSMul_apply _ i

/-- **Scaling multiplies covolume by `|s|ⁿ`.** -/
theorem covolume_scaleBasis (w : Module.Basis ι ℝ (ι → ℝ)) (s : ℝ) (hs : s ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (scaleBasis w s hs))) =
      |s| ^ Fintype.card ι * ZLattice.covolume (Submodule.span ℤ (Set.range w)) := by
  rw [covolume_span, covolume_span]
  have h : (Matrix.of fun i => scaleBasis w s hs i) = s • Matrix.of fun i => w i := by
    ext i j
    simp [scaleBasis_apply]
  rw [h, Matrix.det_smul, abs_mul, abs_pow]

/-- **The archimedean term from covolumes.** For real lattices `L' ≤ L` (spans of real bases `w`, `v`) and the form on `L'`
scaled by `c > 0` (the lattice `√c·L'`): `log covol L − log covol (√c·L') = −log [L : L'] − (n/2) log c`. -/
theorem log_covolume_sub_scale (v w : Module.Basis ι ℝ (ι → ℝ))
    (h : Submodule.span ℤ (Set.range w) ≤ Submodule.span ℤ (Set.range v)) (c : ℝ) (hc : 0 < c) :
    Real.log (ZLattice.covolume (Submodule.span ℤ (Set.range v))) -
        Real.log (ZLattice.covolume
          (Submodule.span ℤ (Set.range (scaleBasis w (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne')))) =
      -Real.log ((Submodule.span ℤ (Set.range w)).toAddSubgroup.relIndex
          (Submodule.span ℤ (Set.range v)).toAddSubgroup) - (Fintype.card ι / 2 : ℝ) * Real.log c := by
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex _ _ h
  rw [covolume_scaleBasis, abs_of_pos (Real.sqrt_pos.mpr hc), ← hdiv]
  have hA : 0 < ZLattice.covolume (Submodule.span ℤ (Set.range v)) :=
    ZLattice.covolume_pos (Submodule.span ℤ (Set.range v))
  have hB : 0 < ZLattice.covolume (Submodule.span ℤ (Set.range w)) :=
    ZLattice.covolume_pos (Submodule.span ℤ (Set.range w))
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [Real.log_mul (by positivity) hB.ne', Real.log_pow, Real.log_sqrt hc.le, Real.log_div hB.ne' hA.ne']
  ring

/-- **`degChangeInf` is the drop in log covolume.** For a modification of real lattices `L' ≤ L` with the form at `∞` on
`L'` scaled by `c > 0`, the change of degree with `∞` as a leg is `log covol L − log covol (√c·L')`. -/
theorem degChangeInf_eq_log_covolume (E : RH.AbsoluteShtuka.LegModification (ι → ℝ))
    (v w : Module.Basis ι ℝ (ι → ℝ)) (hL : E.L = (Submodule.span ℤ (Set.range v)).toAddSubgroup)
    (hL' : E.L' = (Submodule.span ℤ (Set.range w)).toAddSubgroup)
    (h : Submodule.span ℤ (Set.range w) ≤ Submodule.span ℤ (Set.range v)) (c : ℝ) (hc : 0 < c) :
    degChangeInf E (Fintype.card ι) c =
      Real.log (ZLattice.covolume (Submodule.span ℤ (Set.range v))) -
        Real.log (ZLattice.covolume
          (Submodule.span ℤ (Set.range (scaleBasis w (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne')))) := by
  rw [log_covolume_sub_scale v w h c hc, degChangeInf, RH.AbsoluteShtuka.LegModification.degChange,
    RH.AbsoluteShtuka.LegModification.up, RH.AbsoluteShtuka.LegModification.down, hL, hL']
  have hinf : (Submodule.span ℤ (Set.range v)).toAddSubgroup ⊓ (Submodule.span ℤ (Set.range w)).toAddSubgroup =
      (Submodule.span ℤ (Set.range w)).toAddSubgroup := inf_eq_right.mpr h
  rw [hinf, AddSubgroup.relIndex_self]
  simp

end Covolume

section Real

variable {a b : ℚ}

/-- The scales at `∞`: `1, √−a, √−b, √(ab)`. -/
def realScale (a b : ℚ) : Fin 4 → ℝ :=
  ![1, Real.sqrt (-(a : ℝ)), Real.sqrt (-(b : ℝ)), Real.sqrt ((a : ℝ) * b)]

/-- **The real embedding** of `ℍ[ℚ, a, b]`: coordinates in `1, i, j, k`, scaled by `realScale`. -/
def realEmb (x : ℍ[ℚ, a, b]) : Fin 4 → ℝ := fun j => realScale a b j * ((basisOneIJK a 0 b).repr x j : ℝ)

theorem repr_basisOneIJK (x : ℍ[ℚ, a, b]) :
    (basisOneIJK a 0 b).repr x = ![x.re, x.imI, x.imJ, x.imK] := by
  ext j
  fin_cases j <;> simp [basisOneIJK, Module.Basis.ofEquivFun]

/-- **The form at `∞` is `nrd`.** For `a, b < 0` the Euclidean norm of `realEmb x` is the reduced norm of `x`. -/
theorem sum_sq_realEmb (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : ∑ j, realEmb x j ^ 2 = ((nrd x : ℚ) : ℝ) := by
  have ha' : (0 : ℝ) ≤ -(a : ℝ) := by have : (a : ℝ) < 0 := by exact_mod_cast ha
                                      linarith
  have hb' : (0 : ℝ) ≤ -(b : ℝ) := by have : (b : ℝ) < 0 := by exact_mod_cast hb
                                      linarith
  have hab : (0 : ℝ) ≤ (a : ℝ) * b := by nlinarith
  simp only [realEmb, realScale, repr_basisOneIJK, Fin.sum_univ_four, nrd]
  simp [mul_pow, Real.sq_sqrt ha', Real.sq_sqrt hb', Real.sq_sqrt hab]
  ring

/-- The coordinate matrix of `v` in `1, i, j, k`. -/
def coordMatrix (v : Fin 4 → ℍ[ℚ, a, b]) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => (basisOneIJK a 0 b).repr (v i) j

theorem of_realEmb (v : Fin 4 → ℍ[ℚ, a, b]) :
    (Matrix.of fun i => realEmb (v i)) = (coordMatrix v).map (Rat.castHom ℝ) * Matrix.diagonal (realScale a b) := by
  ext i j
  simp [realEmb, coordMatrix, Matrix.mul_diagonal, mul_comm]

theorem prod_realScale (ha : a < 0) (hb : b < 0) : ∏ j, realScale a b j = (a : ℝ) * b := by
  have ha' : (0 : ℝ) ≤ -(a : ℝ) := by have : (a : ℝ) < 0 := by exact_mod_cast ha
                                      linarith
  have hab : (0 : ℝ) ≤ (a : ℝ) * b := by
    have : (a : ℝ) < 0 := by exact_mod_cast ha
    have : (b : ℝ) < 0 := by exact_mod_cast hb
    nlinarith
  have e : ∏ j, realScale a b j = Real.sqrt (-(a : ℝ)) * Real.sqrt (-(b : ℝ)) * Real.sqrt ((a : ℝ) * b) := by
    simp [realScale, Fin.prod_univ_four]
  rw [e, ← Real.sqrt_mul ha', show -(a : ℝ) * -(b : ℝ) = a * b by ring, Real.mul_self_sqrt hab]

theorem det_realEmb (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) :
    (Matrix.of fun i => realEmb (v i)).det = ((coordMatrix v).det : ℝ) * ((a : ℝ) * b) := by
  rw [of_realEmb, Matrix.det_mul, Matrix.det_diagonal, prod_realScale ha hb]
  congr 1
  exact (RingHom.map_det (Rat.castHom ℝ) (coordMatrix v)).symm

/-- **The shift in coordinates**: `C(vπ) = C(v)·Mᵀ`, `M` the matrix of `x ↦ xπ`. -/
theorem coordMatrix_mulRight (v : Fin 4 → ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) :
    coordMatrix (fun i => v i * π) =
      coordMatrix v * (LinearMap.toMatrix (basisOneIJK a 0 b) (basisOneIJK a 0 b) (LinearMap.mulRight ℚ π)).transpose := by
  ext i j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (basisOneIJK a 0 b) (basisOneIJK a 0 b)
    (LinearMap.mulRight ℚ π) (v i)) j
  rw [LinearMap.mulRight_apply] at h
  simp only [coordMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← h]
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem det_coordMatrix_mulRight (v : Fin 4 → ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) :
    (coordMatrix fun i => v i * π).det = (coordMatrix v).det * nrd π ^ 2 := by
  rw [coordMatrix_mulRight, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, det_mulRight]

theorem det_coordMatrix_ne_zero (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) : (coordMatrix bI).det ≠ 0 := by
  have h : coordMatrix ⇑bI = ((basisOneIJK a 0 b).toMatrix bI).transpose := by
    ext i j
    simp [coordMatrix, Module.Basis.toMatrix_apply]
  rw [h, Matrix.det_transpose, ← Module.Basis.det_apply]
  exact (Module.Basis.isUnit_det _ _).ne_zero

/-- A real basis of `ℝ⁴` from four vectors of nonzero determinant. -/
def basisOfDet (u : Fin 4 → Fin 4 → ℝ) (h : (Matrix.of u).det ≠ 0) : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (Matrix.linearIndependent_rows_of_det_ne_zero h) (by simp)

theorem basisOfDet_apply (u : Fin 4 → Fin 4 → ℝ) (h : (Matrix.of u).det ≠ 0) (i : Fin 4) :
    basisOfDet u h i = u i := by
  rw [basisOfDet, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- **The real lattice of `v`**: `realEmb ∘ v` as a real basis, for `v` of nonzero coordinate determinant. -/
def realBasis (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) :
    Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfDet (fun i => realEmb (v i)) (by
    rw [det_realEmb ha hb]
    have : (a : ℝ) * b ≠ 0 := by
      have : (a : ℝ) < 0 := by exact_mod_cast ha
      have : (b : ℝ) < 0 := by exact_mod_cast hb
      nlinarith
    exact mul_ne_zero (by exact_mod_cast hv) this)

/-- **The covolume of the real lattice**: `|det C(v)|·ab`. -/
theorem covolume_realBasis (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb v hv))) =
      |((coordMatrix v).det : ℝ)| * ((a : ℝ) * b) := by
  have hab : (0 : ℝ) < (a : ℝ) * b := by
    have : (a : ℝ) < 0 := by exact_mod_cast ha
    have : (b : ℝ) < 0 := by exact_mod_cast hb
    nlinarith
  rw [covolume_span]
  have h : (Matrix.of fun i => realBasis ha hb v hv i) = Matrix.of fun i => realEmb (v i) := by
    ext i j
    simp [realBasis, basisOfDet_apply]
  rw [h, det_realEmb ha hb, abs_mul, abs_of_pos hab]

/-- **The shift multiplies covolume by `nrd(π)²`**: the real lattice of `vπ` has `nrd(π)²` times the covolume of that
of `v`. -/
theorem covolume_realBasis_mulRight (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b])
    (hv : (coordMatrix v).det ≠ 0) (hvπ : (coordMatrix fun i => v i * π).det ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb (fun i => v i * π) hvπ))) =
      ((nrd π : ℚ) : ℝ) ^ 2 * ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb v hv))) := by
  rw [covolume_realBasis, covolume_realBasis, det_coordMatrix_mulRight, Rat.cast_mul, Rat.cast_pow, abs_mul,
    abs_of_nonneg (sq_nonneg ((nrd π : ℚ) : ℝ))]
  ring

theorem det_coordMatrix_mulRight_ne_zero (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b])
    (hπ : nrd π ≠ 0) : (coordMatrix fun i => bI i * π).det ≠ 0 := by
  rw [det_coordMatrix_mulRight]
  exact mul_ne_zero (det_coordMatrix_ne_zero bI) (pow_ne_zero 2 hπ)

/-- **The scaled shifted lattice**: `covol (√c·(Iπ)) = c²·q²·covol I` for `nrd π = q`. -/
theorem covolume_cd_scaled (ha : a < 0) (hb : b < 0) (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b])
    (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0) (hq : nrd π = q) {c : ℝ} (hc : 0 < c) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (scaleBasis
        (realBasis ha hb (fun i => bI i * π)
          (det_coordMatrix_mulRight_ne_zero bI π (by rw [hq]; exact_mod_cast hq0)))
        (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne'))) =
      c ^ 2 * (q : ℝ) ^ 2 *
        ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb bI (det_coordMatrix_ne_zero bI)))) := by
  have h4 : Real.sqrt c ^ Fintype.card (Fin 4) = c ^ 2 := by
    rw [Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc.le]
  rw [covolume_scaleBasis, covolume_realBasis_mulRight ha hb bI π (det_coordMatrix_ne_zero bI),
    abs_of_pos (Real.sqrt_pos.mpr hc), hq, h4]
  push_cast
  ring

/-- **Čerednik–Drinfeld at `∞`, from covolumes.** For `ℍ[ℚ, a, b]` definite, `I` with `ℚ`-basis `bI` and `nrd π = q`: the
real lattice `√c·(Iπ)` has the covolume of `I` exactly when `c = q⁻¹`. -/
theorem cd_covolume_balanced_iff (ha : a < 0) (hb : b < 0) (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b])
    (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0) (hq : nrd π = q) {c : ℝ} (hc : 0 < c) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (scaleBasis
        (realBasis ha hb (fun i => bI i * π)
          (det_coordMatrix_mulRight_ne_zero bI π (by rw [hq]; exact_mod_cast hq0)))
        (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne'))) =
      ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb bI (det_coordMatrix_ne_zero bI)))) ↔
      c = (q : ℝ)⁻¹ := by
  rw [covolume_cd_scaled ha hb bI π q hq0 hq hc]
  have hA := ZLattice.covolume_pos (Submodule.span ℤ (Set.range (realBasis ha hb bI (det_coordMatrix_ne_zero bI))))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  constructor
  · intro h
    have h1 : ((c * q) ^ 2 - 1) * ZLattice.covolume
        (Submodule.span ℤ (Set.range (realBasis ha hb bI (det_coordMatrix_ne_zero bI)))) = 0 := by
      linear_combination h
    have h1' : (c * q) ^ 2 - 1 = 0 := (mul_eq_zero.mp h1).resolve_right hA.ne'
    have h2 : c * q = 1 := by
      have hpos : 0 < c * q := mul_pos hc hqpos
      nlinarith [sq_nonneg (c * q - 1)]
    exact eq_inv_of_mul_eq_one_left h2
  · rintro rfl
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hqpos.ne'), one_mul]

/-- **`degChangeInf` of the Čerednik–Drinfeld shift is the drop in log covolume** of its real lattices:
`degChangeInf (cdMod …) 4 c = log covol I − log covol (√c·(Iπ))`. -/
theorem cdMod_degChangeInf_eq_covolume (ha : a < 0) (hb : b < 0) (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b])
    (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0) (hq : nrd π = q)
    (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) {c : ℝ} (hc : 0 < c) :
    degChangeInf (cdMod bI π q hq0 hq hle) 4 c =
      Real.log (ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb bI (det_coordMatrix_ne_zero bI))))) -
        Real.log (ZLattice.covolume (Submodule.span ℤ (Set.range (scaleBasis
          (realBasis ha hb (fun i => bI i * π)
            (det_coordMatrix_mulRight_ne_zero bI π (by rw [hq]; exact_mod_cast hq0)))
          (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne')))) := by
  rw [covolume_cd_scaled ha hb bI π q hq0 hq hc, degChangeInf, cdMod_degChange]
  have hA := ZLattice.covolume_pos (Submodule.span ℤ (Set.range (realBasis ha hb bI (det_coordMatrix_ne_zero bI))))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  push_cast
  ring

end Real

end RH.CdBalance
