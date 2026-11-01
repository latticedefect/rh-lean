-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is): the module laid out at Gate A as Plans.Nov01.RicciBrandt.Ricci167, minus the
-- declarations frozen in ['Def_RH_Thesis_RicciBrandt167'], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Vendor.Nov01.Ramanujan167
import Vendor.Nov01.RicciBrandt.QuadBound
import Vendor.Nov01.RicciBrandt.RicciFlow
import Vendor.Nov01.RicciBrandt.IharaRicciOperator
import Vendor.Nov01.RicciBrandt.RicciPhotonProjection
import Vendor.Nov01.RicciBrandt.BrandtData
import Vendor.Nov01.RicciBrandt.DelignePSD167Kernel
import Vendor.Nov01.RicciBrandt.RicciClip
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Nov01.RicciBrandt.RicciFlowMassGap
import Vendor.Nov01.RicciBrandt.ConcreteRamanujan167
import Definitions.Def_RH_Thesis_Brandt167
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_Framework_Brandt
import Definitions.Def_RH_Thesis_RicciBrandt167
import Definitions.Def_RH_Thesis_RicciClip
import Definitions.Def_RH_Thesis_RicciPhotonProjection

/-!
# The Ricci flow on the Brandt graph at level 167, wired to the sealed Ramanujan certificate (rh-lean intake)

Tom (2026-11-01): "what about the ricci scalar metric", "yeah you need to bring that stuff in the dag please".

Sealed and imported: `Vendor.Nov01.Ramanujan167` (`brandt167`, `mass167`; `brandt167_ramanujan_vendored`: a real eigenvector of
`B = B₂(167)` that is mass-orthogonal to the photon `1` has `λ² ≤ 8`). Ported from the thesis (see NOTES.md):
`RicciFlow`, `IharaRicciOperator`, `RicciPhotonProjection` (tower-free), `RicciClip`, and from the thesis RH.Thesis.Framework
`ConcreteRamanujan167`, `BrandtMatrix167`, `RicciFlowMassGap`.

Sections: 1 the two objects are the same matrix; 2 Concrete Ramanujan agrees (the annihilating polynomial);
3 the Eichler-symmetrized `A = N B N⁻¹` and the discharge of `RicciPhotonProjection`'s Ramanujan hypothesis (wire a);
4 the spectral gap `3 - 2√2` of `3 - B` and of the RicciClip operator `H = (3I - B) D` (wire b); 5 the flow
relaxes to the photon at rate `3 - 2√2` (wire b, RicciClip); 6 Ihara pencil and Ricci step on `brandt167`.
-/

namespace RH.Thesis.RicciBrandt167

open Matrix RH.Thesis.Ramanujan167




/-! ## 1. One matrix, three spellings -/

/-- The thesis Framework's `B167` (`BrandtMatrix167`, the object of `RicciFlowMassGap`) is the sealed `brandt167`. -/
theorem brandt167_eq_framework_vendored : brandt167 = RH.Thesis.Framework.Brandt.B167 := by decide +kernel

/-- The `RH.Thesis.BrandtData.B167` (the object of `RicciClip`/`DelignePSD167`) is the sealed `brandt167`. -/
theorem brandt167_eq_brandtData : brandt167 = RH.Thesis.BrandtData.B167 := by decide +kernel

/-- The thesis' Eichler weights `w` and the sealed masses are reciprocal up to 6: `w_i · mass_i = 6`. -/
theorem eichlerWeights_mul_mass : ∀ i, RH.Thesis.BrandtData.eichlerWeights i * mass167 i = 6 := by
  decide +kernel

theorem B167R_eq : RH.Thesis.DelignePSD167.B167R = Bℝ := by
  unfold RH.Thesis.DelignePSD167.B167R
  rw [← brandt167_eq_brandtData]

/-! ## 2. ConcreteRamanujan167 is about this matrix (the annihilating polynomial) -/




set_option maxRecDepth 100000 in
/-- **The characteristic factorization, as a matrix identity checked by the kernel:**
`(B - 3)(B² + B - 1) Q₁₂(B) = 0` over `ℤ`. This is the statement `ConcreteRamanujan167` assumes of `B₂(167)`
(`charpoly = (T - 3)(T² + T - 1) Q₁₂(T)`), here as an annihilation, which is all the Ramanujan argument needs. -/
theorem brandt167_annihilated_vendored :
    (brandt167 - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) * (brandt167 ^ 2 + brandt167 - 1) *
      Q12Mat brandt167 = 0 := by
  unfold Q12Mat
  decide +kernel

theorem annihilated_map (X : Matrix (Fin 15) (Fin 15) ℤ)
    (h : (X - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ)) * (X ^ 2 + X - 1) * Q12Mat X = 0) :
    (X.map (Int.cast : ℤ → ℝ) - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℝ)) *
      (X.map (Int.cast : ℤ → ℝ) ^ 2 + X.map (Int.cast : ℤ → ℝ) - 1) * Q12Mat (X.map (Int.cast : ℤ → ℝ)) = 0 := by
  have h' := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) h
  simp only [Q12Mat, map_mul, map_sub, map_add, map_pow, map_one, map_zsmul, map_zero] at h'
  exact h'

theorem brandt167_annihilated_real :
    (Bℝ - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℝ)) * (Bℝ ^ 2 + Bℝ - 1) * Q12Mat Bℝ = 0 :=
  annihilated_map brandt167 brandt167_annihilated_vendored

theorem eigen_pow {M : Matrix (Fin 15) (Fin 15) ℝ} {v : Fin 15 → ℝ} {l : ℝ} (hv : M *ᵥ v = l • v) :
    ∀ k : ℕ, (M ^ k) *ᵥ v = l ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]

theorem Q12Mat_mulVec {M : Matrix (Fin 15) (Fin 15) ℝ} {v : Fin 15 → ℝ} {l : ℝ} (hv : M *ᵥ v = l • v) :
    Q12Mat M *ᵥ v = RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167.Q12 l • v := by
  unfold Q12Mat RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167.Q12
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, eigen_pow hv, hv]
  module

/-- **Concrete Ramanujan, for the eigenvectors of the sealed matrix.** Every real eigenvector `v ≠ 0` of
`brandt167` whose eigenvalue is not the Eisenstein `3` has `|λ| ≤ 2√2`: the root `λ` of `(T-3)(T²+T-1)Q₁₂` that is
not `3` lies in the Ramanujan interval (`ConcreteRamanujan167.ramanujan_bound_167`). -/
theorem concrete_ramanujan_eigen_vendored (v : Fin 15 → ℝ) (l : ℝ) (hv : Bℝ *ᵥ v = l • v) (hne : v ≠ 0) (hl : l ≠ 3) :
    |l| ≤ 2 * Real.sqrt 2 := by
  have h0 := congrArg (fun X => X *ᵥ v) brandt167_annihilated_real
  simp only [Matrix.zero_mulVec] at h0
  have h2 : (Bℝ ^ 2 + Bℝ - 1) *ᵥ v = (l ^ 2 + l - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, eigen_pow hv, hv]
    module
  have h1 : (Bℝ - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℝ)) *ᵥ v = (l - 3) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv]
    module
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Q12Mat_mulVec hv, Matrix.mulVec_smul, h2,
    Matrix.mulVec_smul, Matrix.mulVec_smul, h1, smul_smul, smul_smul] at h0
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
  have hj3 := congrFun h0 j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj3
  have hprod : RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167.Q12 l * (l ^ 2 + l - 1) * (l - 3) = 0 :=
    (mul_eq_zero.mp hj3).resolve_right hj
  have hq : (l ^ 2 + l - 1) * RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167.Q12 l = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · rw [mul_comm]; exact h
    · exact absurd (sub_eq_zero.mp h) hl
  exact RH.Thesis.Framework.NumberTheory.ConcreteRamanujan167.ramanujan_bound_167 l (by simpa using hq)

/-! ## 3. The Eichler-symmetrized operator and the discharge of the Ramanujan hypothesis (wire a)

`RicciPhotonProjection` works with the real SYMMETRIC `packetV = N B N⁻¹` (`N = diag √mass`, the Eichler normalization),
whose photon is `packetPhoton = N 1 = (√massᵢ)`. At 167: `A167 = N B N⁻¹`, `m167 = N 1`. -/




theorem massR_bounds (i : Fin 15) : 2 ≤ massR i ∧ massR i ≤ 6 := by
  have h : ∀ i : Fin 15, (2 : ℤ) ≤ mass167 i ∧ mass167 i ≤ 6 := by decide +kernel
  exact ⟨by show (2 : ℝ) ≤ (mass167 i : ℝ); exact_mod_cast (h i).1,
    by show (mass167 i : ℝ) ≤ 6; exact_mod_cast (h i).2⟩

theorem massR_pos (i : Fin 15) : 0 < massR i := by linarith [(massR_bounds i).1]




theorem sqm_pos (i : Fin 15) : 0 < sqm i := Real.sqrt_pos.mpr (massR_pos i)

theorem sqm_sq (i : Fin 15) : sqm i ^ 2 = massR i := Real.sq_sqrt (massR_pos i).le







theorem Bℝ_selfadj (i j : Fin 15) : massR i * Bℝ i j = massR j * Bℝ j i := by
  have h := congrFun (congrFun brandt167_selfAdjoint_vendored i) j
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply] at h
  have h' : ((mass167 i * brandt167 i j : ℤ) : ℝ) = ((mass167 j * brandt167 j i : ℤ) : ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) h
  simpa [Bℝ, massR] using h'

theorem Bℝ_row_sum (i : Fin 15) : ∑ j, Bℝ i j = 3 := by
  have h := congrFun brandt167_row_sum_vendored i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  have h' : ((∑ j, brandt167 i j : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h
  simpa [Bℝ] using h'

theorem A167_symm : A167ᵀ = A167 := by
  ext i j
  simp only [A167, Matrix.transpose_apply, Matrix.of_apply]
  have hi := sqm_pos i
  have hj := sqm_pos j
  have hs := Bℝ_selfadj i j
  rw [← sqm_sq i, ← sqm_sq j] at hs
  rw [div_eq_div_iff hi.ne' hj.ne']
  nlinarith [hs]

theorem A167_photon : A167 *ᵥ m167 = (3 : ℝ) • m167 := by
  funext i
  have hj : ∀ j, A167 i j * m167 j = sqm i * Bℝ i j := fun j => by
    have := (sqm_pos j).ne'
    simp only [A167, Matrix.of_apply, m167]
    field_simp
  calc (A167 *ᵥ m167) i = ∑ j, A167 i j * m167 j := rfl
    _ = ∑ j, sqm i * Bℝ i j := Finset.sum_congr rfl fun j _ => hj j
    _ = sqm i * ∑ j, Bℝ i j := (Finset.mul_sum _ _ _).symm
    _ = ((3 : ℝ) • m167) i := by rw [Bℝ_row_sum]; simp [m167]; ring

theorem m167_ne_zero : m167 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp only [m167, Pi.zero_apply] at this
  exact (sqm_pos 0).ne' this

/-- Eigenvectors of `A167` are `N`-conjugates of eigenvectors of `B`; photon-orthogonality is mass-orthogonality. -/
theorem A167_eigen_to_B (w : Fin 15 → ℝ) (l : ℝ) (hw : A167 *ᵥ w = l • w) (hperp : m167 ⬝ᵥ w = 0) (hne : w ≠ 0) :
    ∃ v : Fin 15 → ℝ, Bℝ *ᵥ v = l • v ∧ (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 ∧ v ≠ 0 := by
  refine ⟨fun i => w i / sqm i, ?_, ?_, ?_⟩
  · funext i
    have hi := congrFun hw i
    have hsi := (sqm_pos i).ne'
    have e : (A167 *ᵥ w) i = sqm i * (Bℝ *ᵥ fun j => w j / sqm j) i := by
      simp only [Matrix.mulVec, dotProduct, A167, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith
  · have : ∀ i, (mass167 i : ℝ) * (w i / sqm i) = m167 i * w i := fun i => by
      have hs := (sqm_pos i).ne'
      have h2 : sqm i ^ 2 = (mass167 i : ℝ) := sqm_sq i
      simp only [m167]
      rw [← h2]
      field_simp
    simp only [dotProduct, this]
    exact hperp
  · intro h
    apply hne
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, div_eq_zero_iff] at this
    exact this.resolve_right (sqm_pos i).ne'

/-- **The sealed certificate, as the eigenvalue hypothesis for `A167`.** -/
theorem A167_ramanujan_eigen (w : Fin 15 → ℝ) (l : ℝ) (hne : w ≠ 0) (hperp : m167 ⬝ᵥ w = 0)
    (hw : A167 *ᵥ w = l • w) : l ^ 2 ≤ 8 := by
  obtain ⟨v, hv, hvp, hvne⟩ := A167_eigen_to_B w l hw hperp hne
  exact brandt167_ramanujan_vendored v l hv hvp hvne

theorem two_sqrt_two_sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [this]

/-- **The quadratic-form Ramanujan hypothesis of `RicciPhotonProjection`, at level 167.** -/
theorem A167_ramanujan_quad (w : Fin 15 → ℝ) (hperp : m167 ⬝ᵥ w = 0) :
    |w ⬝ᵥ (A167 *ᵥ w)| ≤ 2 * Real.sqrt 2 * (w ⬝ᵥ w) :=
  quad_abs_le_cusp A167 A167_symm m167 m167_ne_zero 3 A167_photon (by positivity)
    (fun v l hv hp hvl => by rw [two_sqrt_two_sq]; exact A167_ramanujan_eigen v l hv hp hvl) w hperp

open RH.Thesis.RicciPhotonProjection in
/-- **WIRE (a). The Ricci fixed space at level 167 is exactly the photon line**, by the thesis'
`normalizedLaplacian_kernel_eq_photon` with its explicit cusp-Ramanujan hypothesis discharged by
`brandt167_ramanujan_vendored` (via the spectral theorem, `QuadBound`). `normalizedLaplacian A167 2 = 3 I - A167`
is the Eichler-symmetrized `3 - B`, the unit photon is `√mass / √83`. -/
theorem ricci_fixed_space_167_vendored (w : Fin 15 → ℝ) :
    normalizedLaplacian A167 2 *ᵥ w = 0 ↔ photonProjector (unitPhoton m167) *ᵥ w = w := by
  refine normalizedLaplacian_kernel_eq_photon A167 m167 m167_ne_zero Nat.prime_two ?_ ?_ w
  · have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [h3]; exact A167_photon
  · intro w hw
    simpa using A167_ramanujan_quad w hw

/-! ## 4. The spectral gap `3 - 2√2` (wire b)

First `3 - B` itself on photon-free eigenvectors (this section's first theorem), then the thesis' RicciClip operator
`H = M167R = (3 I - B) D` (`D = diag(w)`, `w = 6/mass`), whose Euclidean gap on the complement of its kernel is the same
`3 - 2√2` (`M167R_quad_lower_vendored`) because `max mass = 6`: `x ⬝ H x = 6 z ⬝ (3 - A) z` with `z = N⁻¹ x`. -/

open RH.Thesis.DelignePSD167

/-- **WIRE (b), eigenvector form.** A photon-free real eigenvector `B v = λ v` has `3 - λ ≥ 3 - 2√2 > 0`: the Ricci
Laplacian `3 - B` has a spectral gap `3 - 2√2 = (√2 - 1)²` off the photon (`RH.Thesis.RicciFlow.spectral_gap_pos` at
`q = 2`), by the sealed `brandt167_ramanujan_vendored`. -/
theorem ricci_gap_eigen_vendored (v : Fin 15 → ℝ) (l : ℝ) (hv : Bℝ *ᵥ v = l • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    3 - 2 * Real.sqrt 2 ≤ 3 - l ∧ 0 < 3 - 2 * Real.sqrt 2 ∧ |l| ≤ 2 * Real.sqrt 2 := by
  have h8 := brandt167_ramanujan_vendored v l hv hperp hne
  have habs : |l| ≤ 2 * Real.sqrt 2 :=
    abs_le_of_sq_le_sq (by rw [two_sqrt_two_sq]; exact h8) (by positivity)
  have hg : 0 < ((2 : ℝ) + 1) - 2 * Real.sqrt 2 := RH.Thesis.RicciFlow.spectral_gap_pos 2 (by norm_num)
  refine ⟨?_, by linarith, habs⟩
  linarith [(abs_le.mp habs).2]

/-- the thesis' Eichler weights as reals -/
abbrev wR (i : Fin 15) : ℝ := (RH.Thesis.BrandtData.eichlerWeights i : ℝ)

theorem wR_eq (i : Fin 15) : wR i = 6 / massR i := by
  have h : ((RH.Thesis.BrandtData.eichlerWeights i : ℤ) : ℝ) * (mass167 i : ℝ) = 6 := by
    exact_mod_cast eichlerWeights_mul_mass i
  have := (massR_pos i).ne'
  show ((RH.Thesis.BrandtData.eichlerWeights i : ℤ) : ℝ) = 6 / (mass167 i : ℝ)
  field_simp
  exact h

theorem D167R_eq : D167R = Matrix.diagonal wR := by
  show (RH.Thesis.BrandtData.D167.map (Int.cast : ℤ → ℝ)) = _
  unfold RH.Thesis.BrandtData.D167
  exact Matrix.diagonal_map (by norm_num)

noncomputable def zOf (x : Fin 15 → ℝ) : Fin 15 → ℝ := fun i => x i / sqm i

theorem quadM_eq (x : Fin 15 → ℝ) :
    x ⬝ᵥ (M167R *ᵥ x) = 6 * (zOf x ⬝ᵥ (((3 : ℝ) • 1 - A167) *ᵥ zOf x)) := by
  have e1 : x ⬝ᵥ (M167R *ᵥ x) = ∑ i, 3 * wR i * x i ^ 2 - ∑ i, ∑ j, x i * Bℝ i j * (wR j * x j) := by
    unfold M167R
    have hDx : diagonal wR *ᵥ x = fun j => wR j * x j := by
      funext j; simp [Matrix.mulVec_diagonal]
    rw [B167R_eq, D167R_eq, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      hDx]
    simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : zOf x ⬝ᵥ (((3 : ℝ) • 1 - A167) *ᵥ zOf x) =
      ∑ i, 3 * zOf x i ^ 2 - ∑ i, ∑ j, zOf x i * (sqm i * Bℝ i j / sqm j) * zOf x j := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec, A167, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hs := (sqm_pos i).ne'
    rw [wR_eq, zOf, ← sqm_sq i]
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := (sqm_pos i).ne'
    have hj := (sqm_pos j).ne'
    rw [wR_eq, zOf, zOf, ← sqm_sq j]
    field_simp

/-- `L = 3 I - A167`. -/
noncomputable def L167 : Matrix (Fin 15) (Fin 15) ℝ := (3 : ℝ) • 1 - A167

theorem L167_symm : L167ᵀ = L167 := by
  unfold L167
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, A167_symm]

theorem L167_photon : L167 *ᵥ m167 = 0 := by
  unfold L167
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, A167_photon, sub_self]

theorem m167_dot_pos : 0 < m167 ⬝ᵥ m167 := by
  have h := (Matrix.dotProduct_self_star_pos_iff (v := m167)).mpr m167_ne_zero
  simpa using h

theorem dot_L_m (zp : Fin 15 → ℝ) : m167 ⬝ᵥ (L167 *ᵥ zp) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, L167_symm, L167_photon]
  simp

/-- Split off the photon component in the `A167` coordinates. -/
theorem split_photon (z : Fin 15 → ℝ) :
    ∃ (c : ℝ) (zp : Fin 15 → ℝ), m167 ⬝ᵥ zp = 0 ∧ z = zp + c • m167 ∧
      z ⬝ᵥ (L167 *ᵥ z) = zp ⬝ᵥ (L167 *ᵥ zp) ∧ z ⬝ᵥ z = zp ⬝ᵥ zp + c ^ 2 * (m167 ⬝ᵥ m167) := by
  have hmm := m167_dot_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (m167 ⬝ᵥ m167) = m167 ⬝ᵥ z :=
    ⟨(m167 ⬝ᵥ z) / (m167 ⬝ᵥ m167), by field_simp⟩
  set zp := z - c • m167 with hzp
  have hz : z = zp + c • m167 := by simp [zp]
  have hp : m167 ⬝ᵥ zp = 0 := by
    rw [hzp, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [hc, mul_comm c (m167 ⬝ᵥ m167)]
  refine ⟨c, zp, hp, hz, ?_, ?_⟩
  · conv_lhs => rw [hz]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, L167_photon, smul_zero, add_zero]
    rw [add_dotProduct, smul_dotProduct, ← dotProduct_comm, dot_L_m]
    simp
  · conv_lhs => rw [hz]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, dotProduct_comm zp m167, hp]
    simp only [smul_eq_mul]
    ring


theorem dot_L (w : Fin 15 → ℝ) : w ⬝ᵥ (L167 *ᵥ w) = 3 * (w ⬝ᵥ w) - w ⬝ᵥ (A167 *ᵥ w) := by
  unfold L167
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- The spectral gap of the Eichler-symmetrized Laplacian `3 I - A167` on the photon-orthogonal complement. -/
theorem L167_gap_quad (w : Fin 15 → ℝ) (hp : m167 ⬝ᵥ w = 0) :
    (3 - 2 * Real.sqrt 2) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (L167 *ᵥ w) := by
  have h := (abs_le.mp (A167_ramanujan_quad w hp)).2
  rw [dot_L]
  nlinarith

theorem L167_upper_quad (w : Fin 15 → ℝ) (hp : m167 ⬝ᵥ w = 0) :
    w ⬝ᵥ (L167 *ᵥ w) ≤ (3 + 2 * Real.sqrt 2) * (w ⬝ᵥ w) := by
  have h := (abs_le.mp (A167_ramanujan_quad w hp)).1
  rw [dot_L]
  nlinarith

theorem gap_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  have h := RH.Thesis.RicciFlow.spectral_gap_pos 2 (by norm_num)
  linarith

theorem quadM_eq_L (x : Fin 15 → ℝ) :
    x ⬝ᵥ (M167R *ᵥ x) = 6 * (zOf x ⬝ᵥ (L167 *ᵥ zOf x)) := quadM_eq x

theorem zp_coord {z zp : Fin 15 → ℝ} {c : ℝ} (hz : z = zp + c • m167) (i : Fin 15) :
    zp i = z i - c * sqm i := by
  have := congrFun hz i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m167] at this
  linarith

/-- **The spectral gap of the RicciClip operator `H = (3I - B) D`**, on the Euclidean complement of its kernel
(the photon `1/w = mass/6`, i.e. `Σ massᵢ xᵢ = 0`): `x ⬝ H x ≥ (3 - 2√2) (x ⬝ x)`. -/
theorem M167R_quad_lower_vendored (x : Fin 15 → ℝ) (hx : (fun i => (mass167 i : ℝ)) ⬝ᵥ x = 0) :
    (3 - 2 * Real.sqrt 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M167R *ᵥ x) := by
  obtain ⟨c, zp, hp, hz, hLz, -⟩ := split_photon (zOf x)
  have h1 : x ⬝ᵥ (M167R *ᵥ x) = 6 * (zp ⬝ᵥ (L167 *ᵥ zp)) := by rw [quadM_eq_L, hLz]
  have h2 := L167_gap_quad zp hp
  have h3 : x ⬝ᵥ x ≤ 6 * (zp ⬝ᵥ zp) := by
    have hterm : ∀ i, x i * x i ≤ 6 * (zp i * zp i) + 2 * c * (massR i * x i) := fun i => by
      have hz' := zp_coord hz i
      have hs := (sqm_pos i).ne'
      have h2 := sqm_sq i
      have hb := (massR_bounds i).2
      have hm := massR_pos i
      have e : massR i * (zp i * zp i) = (x i - c * massR i) ^ 2 := by
        rw [hz']
        simp only [zOf]
        rw [← h2]
        field_simp
      have : massR i * (zp i * zp i) ≤ 6 * (zp i * zp i) :=
        mul_le_mul_of_nonneg_right hb (mul_self_nonneg _)
      nlinarith [sq_nonneg (c * massR i)]
    calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
      _ ≤ ∑ i, (6 * (zp i * zp i) + 2 * c * (massR i * x i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = 6 * (zp ⬝ᵥ zp) + 2 * c * ((fun i => (mass167 i : ℝ)) ⬝ᵥ x) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ = 6 * (zp ⬝ᵥ zp) := by rw [hx]; ring
  have hg := gap_pos
  have h4 : (3 - 2 * Real.sqrt 2) * (x ⬝ᵥ x) ≤ (3 - 2 * Real.sqrt 2) * (6 * (zp ⬝ᵥ zp)) :=
    mul_le_mul_of_nonneg_left h3 hg.le
  rw [h1]
  nlinarith

/-- The matching upper bound, for every `x`: the spectrum of `H` lies in `[0, 3(3+2√2)] ⊂ [0, 18)`. -/
theorem M167R_quad_upper (x : Fin 15 → ℝ) :
    x ⬝ᵥ (M167R *ᵥ x) ≤ 3 * (3 + 2 * Real.sqrt 2) * (x ⬝ᵥ x) := by
  obtain ⟨c, zp, hp, hz, hLz, hzz⟩ := split_photon (zOf x)
  have h1 : x ⬝ᵥ (M167R *ᵥ x) = 6 * (zp ⬝ᵥ (L167 *ᵥ zp)) := by rw [quadM_eq_L, hLz]
  have h2 := L167_upper_quad zp hp
  have h5 : zOf x ⬝ᵥ zOf x ≤ (x ⬝ᵥ x) / 2 := by
    have hterm : ∀ i, zOf x i * zOf x i ≤ (x i * x i) / 2 := fun i => by
      have hs := (sqm_pos i).ne'
      have h2 := sqm_sq i
      have hb := (massR_bounds i).1
      simp only [zOf]
      have e : x i / sqm i * (x i / sqm i) = (x i * x i) / massR i := by
        rw [← h2]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (mul_self_nonneg _) (by norm_num) hb
    calc zOf x ⬝ᵥ zOf x = ∑ i, zOf x i * zOf x i := rfl
      _ ≤ ∑ i, (x i * x i) / 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (x ⬝ᵥ x) / 2 := by rw [← Finset.sum_div]; rfl
  have hmm := m167_dot_pos
  have h6 : zp ⬝ᵥ zp ≤ zOf x ⬝ᵥ zOf x := by nlinarith [sq_nonneg c]
  have hzp0 : 0 ≤ zp ⬝ᵥ zp := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs2 : 0 ≤ 3 + 2 * Real.sqrt 2 := by positivity
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h6 hs2]


/-! ## 5. The flow relaxes to the photon (wire b, RicciClip)

`RicciClip.flowIter_rate_gap` needs the mass gap as a hypothesis (`hgap`) and `RicciClip.H167_ker_eq_span_photon` gives
the kernel; here the gap is discharged by the sealed certificate. -/

open RH.Thesis.RicciClip RH.Thesis.SpectralBridge
open scoped InnerProductSpace

theorem M167R_symm : M167Rᵀ = M167R := by
  have h := RH.Thesis.DelignePSD167Kernel.deligne_psd_167_kernel.isHermitian
  unfold Matrix.IsHermitian at h
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem photonVec_eq : photonVec = (1 / 6 : ℝ) • (fun i => (mass167 i : ℝ)) := by
  funext i
  simp only [photonVec, Pi.smul_apply, smul_eq_mul]
  have := wR_eq i
  have hw : (RH.Thesis.BrandtData.eichlerWeights i : ℝ) = 6 / massR i := this
  rw [hw]
  have := (massR_pos i).ne'
  show 1 / (6 / massR i) = 1 / 6 * massR i
  field_simp

/-- Eigenvalues of the RicciClip operator `H` on `ℝ¹⁵`: nonnegative, at most `3(3+2√2) < 18`, and either `0` or
at least the gap `3 - 2√2`. -/
theorem M167R_eigen_bounds (x : Fin 15 → ℝ) (g : ℝ) (hx : x ≠ 0) (hg : M167R *ᵥ x = g • x) :
    g ≤ 3 * (3 + 2 * Real.sqrt 2) ∧ 0 ≤ g ∧ (g ≠ 0 → 3 - 2 * Real.sqrt 2 ≤ g) := by
  have hxx : 0 < x ⬝ᵥ x := by
    have h := (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
    simpa using h
  have hq : x ⬝ᵥ (M167R *ᵥ x) = g * (x ⬝ᵥ x) := by
    rw [hg, dotProduct_smul, smul_eq_mul]
  have hup := M167R_quad_upper x
  have hnn : 0 ≤ x ⬝ᵥ (M167R *ᵥ x) := by
    have := RH.Thesis.DelignePSD167Kernel.deligne_psd_167_kernel.dotProduct_mulVec_nonneg x
    simpa using this
  refine ⟨?_, ?_, fun hg0 => ?_⟩
  · rw [hq] at hup; exact le_of_mul_le_mul_right hup hxx
  · rw [hq] at hnn; exact nonneg_of_mul_nonneg_left hnn hxx
  · -- g ≠ 0 forces x ⊥ photon: photon ⬝ (H x) = (H photon) ⬝ x = 0
    have hph : photonVec ⬝ᵥ x = 0 := by
      have h1 : photonVec ⬝ᵥ (M167R *ᵥ x) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, M167R_symm,
          RH.Thesis.RicciClip.photon_mem_ker_M167R]
        simp
      rw [hg, dotProduct_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hg0
    have hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ x = 0 := by
      rw [photonVec_eq, smul_dotProduct, smul_eq_mul] at hph
      have : (1 / 6 : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hph).resolve_left this
    have hlow := M167R_quad_lower_vendored x hperp
    rw [hq] at hlow
    exact le_of_mul_le_mul_right hlow hxx


/-- `3(3+2√2) < 18` (since `2√2 < 3`). -/
theorem top_lt_18 : 3 * (3 + 2 * Real.sqrt 2) < 18 := by
  have := gap_pos
  linarith

/-- **WIRE (b), the flow. The Ricci flow `x ↦ x - dt · H x` on the Brandt graph at 167 relaxes to the photon line at
rate at least `3 - 2√2`.** For every step `0 ≤ dt ≤ 1/18` and every start `x`, there is a scalar `c` with
`‖x_N - c · photon‖ ≤ (1 - dt (3 - 2√2))^N ‖x‖` for all `N`, where `x_N` is the `N`-fold iterate of the thesis' `RicciClip`
flow of `H = (3I - B) D`. (This is `RicciClip.flowIter_rate_gap` with its mass-gap hypothesis `hgap` discharged by the sealed
Ramanujan certificate, and `RicciClip.H167_ker_eq_span_photon` identifying the limit.) -/
theorem ricci_flow_gap_167_vendored (dt : ℝ) (hdt0 : 0 ≤ dt) (hdt : dt ≤ 1 / 18) (x : Vec 15) :
    ∃ c : ℝ, ∀ N : ℕ,
      ‖flowIter dt H167 N x - c • photonEuclid‖ ≤ (1 - dt * (3 - 2 * Real.sqrt 2)) ^ N * ‖x‖ := by
  have hn : Module.finrank ℝ (Vec 15) = 15 := finrank_euclideanSpace_fin
  set b := H167_isSymmetric.eigenvectorBasis hn
  set g := H167_isSymmetric.eigenvalues hn
  have hg : ∀ i, H167 (b i) = g i • b i := H167_isSymmetric.apply_eigenvectorBasis hn
  have hb : ∀ i, (b i).ofLp ≠ 0 := by
    intro i h0
    have : b i = 0 := by
      apply WithLp.ofLp_injective 2
      simpa using h0
    have h1 := b.orthonormal.1 i
    rw [this] at h1
    simp at h1
  have hev : ∀ i, M167R *ᵥ (b i).ofLp = g i • (b i).ofLp := by
    intro i
    have h := congrArg WithLp.ofLp (hg i)
    rw [H167_ofLp_apply] at h
    simpa using h
  have hbd := fun i => M167R_eigen_bounds _ _ (hb i) (hev i)
  have hgam := gap_pos
  have hmem : H167 (kernelProj b g x) = 0 := kernelProj_mem_ker b g hg x
  obtain ⟨c, hc⟩ := H167_ker_eq_span_photon (kernelProj b g x) hmem
  refine ⟨c, fun N => ?_⟩
  rw [← hc]
  refine flowIter_rate_gap b g hg dt (3 - 2 * Real.sqrt 2) hdt0 (by positivity) ?_
    (fun i hi => (hbd i).2.2 hi) (fun i => ?_) x N
  · have : Real.sqrt 2 ≥ 0 := Real.sqrt_nonneg 2
    nlinarith
  · have h1 := (hbd i).1
    have h2 := (hbd i).2.1
    have h3 := top_lt_18
    nlinarith

/-- The convergence form: the flow converges to a point of the photon line, geometrically. -/
theorem ricci_flow_tendsto_167_vendored (dt : ℝ) (hdt0 : 0 < dt) (hdt : dt ≤ 1 / 18) (x : Vec 15) :
    ∃ c : ℝ, Filter.Tendsto (fun N => flowIter dt H167 N x) Filter.atTop (nhds (c • photonEuclid)) := by
  obtain ⟨c, hc⟩ := ricci_flow_gap_167_vendored dt hdt0.le hdt x
  refine ⟨c, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgam := gap_pos
  have hr0 : 0 ≤ 1 - dt * (3 - 2 * Real.sqrt 2) := by
    have : Real.sqrt 2 ≥ 0 := Real.sqrt_nonneg 2
    nlinarith
  have hr1 : 1 - dt * (3 - 2 * Real.sqrt 2) < 1 := by nlinarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖x‖
  rw [zero_mul] at ht
  exact squeeze_zero (fun N => norm_nonneg _) hc ht


/-! ## 6. The Ihara pencil and the Ricci step on `brandt167` (IharaRicciOperator, tower-free) -/

open RH.Thesis.IharaRicciOperator

/-- `B₂(167)` over `ℂ`: the operator `T_2` on which the pencil and the flow act. -/
abbrev Bℂ : Matrix (Fin 15) (Fin 15) ℂ := brandt167.map (Int.cast : ℤ → ℂ)

theorem Bℂ_ward : Bℂ *ᵥ (fun _ => (1 : ℂ)) = (((2 : ℕ) : ℂ) + 1) • (fun _ => (1 : ℂ)) := by
  funext i
  have h := congrFun brandt167_row_sum_vendored i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  have h' : ((∑ j, brandt167 i j : ℤ) : ℂ) = ((3 : ℤ) : ℂ) := congrArg (Int.cast : ℤ → ℂ) h
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  push_cast at h' ⊢
  simpa [Bℂ, Matrix.map_apply] using h'.trans (by norm_num)

/-- The photon is the flow-fixed mode and the pencil's photon factor is `(1-u)(1-2u)`. -/
theorem pencil_photon_factor_167 (u : ℂ) :
    iharaPencil Bℂ 2 u *ᵥ (fun _ => (1 : ℂ)) = ((1 - u) * (1 - ((2 : ℕ) : ℂ) * u)) • (fun _ => (1 : ℂ)) :=
  pencil_photon_factor Bℂ Bℂ_ward u

theorem ricci_kills_photon_167 : heckeLaplacian Bℂ 2 *ᵥ (fun _ => (1 : ℂ)) = 0 :=
  laplacian_kills_photon Bℂ Bℂ_ward

/-- With `dt = 1/3` the Ricci step IS the normalized Hecke operator `B/3` (the Brandt Markov operator). -/
theorem ricciStep_167 : ricciStep Bℂ 2 (1 / (((2 : ℕ) : ℂ) + 1)) = (1 / (((2 : ℕ) : ℂ) + 1)) • Bℂ :=
  ricciStep_eq_scaled_tooth Bℂ 2

/-- The Ihara pencil acts on a real eigenvector of `B` by the scalar `1 - uλ + 2u²`. -/
theorem pencil_eigen_167 (v : Fin 15 → ℝ) (l : ℝ) (hv : Bℝ *ᵥ v = l • v) (u : ℂ) :
    iharaPencil Bℂ 2 u *ᵥ (fun i => (v i : ℂ)) = (1 - u * (l : ℂ) + 2 * u ^ 2) • (fun i => (v i : ℂ)) := by
  have hvc : Bℂ *ᵥ (fun i => (v i : ℂ)) = (l : ℂ) • (fun i => (v i : ℂ)) := by
    funext i
    have h := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Bℝ, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' := congrArg (Complex.ofReal) h
    simp only [Matrix.mulVec, dotProduct, Bℂ, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at h'
    exact_mod_cast h'
  unfold iharaPencil
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hvc]
  funext i
  simp
  ring

/-- **The Ihara pencil and the sealed Ihara RH are the same statement.** If the Ihara pencil of `B₂(167)` at `u` kills a
photon-free real eigenvector, then `‖u‖² = 1/2`: the zero lies on the critical circle. -/
theorem ihara_pencil_kernel_on_circle (v : Fin 15 → ℝ) (l : ℝ) (hv : Bℝ *ᵥ v = l • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hker : iharaPencil Bℂ 2 u *ᵥ (fun i => (v i : ℂ)) = 0) : Complex.normSq u = 1 / 2 := by
  rw [pencil_eigen_167 v l hv u] at hker
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
  have hj' := congrFun hker j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj'
  have hscal : 1 - u * (l : ℂ) + 2 * u ^ 2 = 0 :=
    (mul_eq_zero.mp hj').resolve_right (by exact_mod_cast hj)
  exact brandt167_ihara_rh_vendored v l hv hperp hne u (by linear_combination hscal)

/-- The Ricci mode contraction at `dt = 1/3`: a photon-free mode is multiplied by `λ/3`, `|λ/3| ≤ 2√2/3 < 1`
(`IharaRicciOperator.ramanujan_mode_contraction` at `q = 2`, fed by the sealed certificate). -/
theorem ricci_mode_contraction_167 (v : Fin 15 → ℝ) (l : ℝ) (hv : Bℝ *ᵥ v = l • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    |1 - (1 / ((2 : ℝ) + 1)) * ((2 : ℝ) + 1 - l)| ≤ 2 * Real.sqrt 2 / 3 ∧ 2 * Real.sqrt 2 / 3 < 1 := by
  have habs := (ricci_gap_eigen_vendored v l hv hperp hne).2.2
  have h := ramanujan_mode_contraction (q := 2) (lam := l) (by norm_num) (by simpa using habs)
  norm_num at h ⊢
  exact h

/-! ## 7. The connectivity data of `RicciFlowMassGap` is about the same matrix -/

theorem brandt167_connected_spanning_tree :
    0 < brandt167 0 1 ∧ 0 < brandt167 1 2 ∧ 0 < brandt167 1 3 ∧
    0 < brandt167 2 9 ∧ 0 < brandt167 2 11 ∧ 0 < brandt167 3 4 ∧ 0 < brandt167 3 6 ∧
    0 < brandt167 9 10 ∧ 0 < brandt167 9 12 ∧ 0 < brandt167 4 5 ∧ 0 < brandt167 4 8 ∧
    0 < brandt167 6 7 ∧ 0 < brandt167 10 14 ∧ 0 < brandt167 8 13 := by
  rw [brandt167_eq_framework_vendored]
  exact RH.Thesis.Framework.YangMills.RicciFlowMassGap.B167_connected_spanning_tree

end RH.Thesis.RicciBrandt167
