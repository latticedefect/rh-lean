import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_Metric
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
import Theorems.Thm_RH_BrandtTower_ip_self_re_nonneg
import Theorems.Thm_RH_BrandtTower_ip_mulVec_photon
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_conj
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_photon_mulVec
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_mass_pos
import Theorems.Thm_RH_BrandtTower_T_photon
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_MaximalLam1_isMaximalOrder_Lam1
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam1
import Theorems.Thm_RH_BrandtTower_pen_add_right
import Theorems.Thm_RH_BrandtTower_pen_add_left
import Theorems.Thm_RH_BrandtTower_pen_smul_left
import Theorems.Thm_RH_BrandtTower_pen_smul_right
import Theorems.Thm_RH_BrandtTower_pen_conj
import Theorems.Thm_RH_BrandtTower_pen_cusp_nonneg
import Theorems.Thm_RH_BrandtTower_ip_def

namespace RH.NaturalHodgeWiring

open RH.BrandtTower Matrix

section Forms
variable {p : ℕ} (B : BrandtTower p)

lemma real_smul_vec (c : ℝ) (u : Fin B.H → ℂ) : c • u = (c : ℂ) • u := by
  funext i; simp [Complex.real_smul]

lemma ip_add_left' (u u' v : Fin B.H → ℂ) : B.ip (u + u') v = B.ip u v + B.ip u' v := by
  rw [← B.ip_conj v (u + u'), B.ip_add_right, map_add, B.ip_conj, B.ip_conj]

lemma ip_rsmul_left (c : ℝ) (u v : Fin B.H → ℂ) : B.ip (c • u) v = (c : ℂ) * B.ip u v := by
  rw [real_smul_vec, B.ip_smul_left]; simp

lemma ip_rsmul_right (c : ℝ) (u v : Fin B.H → ℂ) : B.ip u (c • v) = (c : ℂ) * B.ip u v := by
  rw [real_smul_vec, B.ip_smul_right]

/-- The photon coefficient `Re ⟪𝟙, u⟫`. -/
noncomputable def pc (u : Fin B.H → ℂ) : ℝ := (B.ip (photon B.H) u).re

lemma pc_add (u v : Fin B.H → ℂ) : pc B (u + v) = pc B u + pc B v := by
  simp [pc, B.ip_add_right]

lemma pc_smul (c : ℝ) (u : Fin B.H → ℂ) : pc B (c • u) = c * pc B u := by
  simp [pc, ip_rsmul_right]

noncomputable def brandtForm : LinearMap.BilinForm ℝ (Fin B.H → ℂ) :=
  LinearMap.mk₂ ℝ (fun u v => -(B.ip u v).re + 2 * pc B u * pc B v / B.mass)
    (fun u u' v => by
      simp only [ip_add_left', Complex.add_re, pc_add]; ring)
    (fun c u v => by
      simp only [ip_rsmul_left, pc_smul, Complex.re_ofReal_mul]; ring)
    (fun u v v' => by
      simp only [B.ip_add_right, Complex.add_re, pc_add]; ring)
    (fun c u v => by
      simp only [ip_rsmul_right, pc_smul, Complex.re_ofReal_mul]; ring)

lemma brandtForm_apply (u v : Fin B.H → ℂ) :
    brandtForm B u v = -(B.ip u v).re + 2 * pc B u * pc B v / B.mass := rfl


lemma brandtForm_symm (u v : Fin B.H → ℂ) : brandtForm B u v = brandtForm B v u := by
  have h : (B.ip u v).re = (B.ip v u).re := by
    rw [← B.ip_conj u v]; simp
  simp only [brandtForm_apply, h]; ring

/-- The unit-normalised photon `mass^{-1/2} • 𝟙`. -/
noncomputable def unitPhoton : Fin B.H → ℂ := (B.mass ^ (-(1 / 2 : ℝ))) • photon B.H

lemma pc_photon : pc B (photon B.H) = B.mass := by
  simp [pc, B.ip_photon_photon]

lemma ip_photon_right_re (u : Fin B.H → ℂ) : (B.ip u (photon B.H)).re = pc B u := by
  rw [pc, ← B.ip_conj]; simp

lemma brandtForm_photon_right (hH : 0 < B.H) (u : Fin B.H → ℂ) :
    brandtForm B u (photon B.H) = pc B u := by
  have hm := B.mass_pos hH
  rw [brandtForm_apply, ip_photon_right_re, pc_photon]
  field_simp; ring

lemma brandtForm_photon_left (hH : 0 < B.H) (u : Fin B.H → ℂ) :
    brandtForm B (photon B.H) u = pc B u := by
  rw [brandtForm_symm, brandtForm_photon_right B hH]

lemma unitPhoton_eq (c : ℝ) : (c • photon B.H : Fin B.H → ℂ) = c • photon B.H := rfl

lemma brandtForm_unit_pos (hH : 0 < B.H) :
    0 < brandtForm B (unitPhoton B) (unitPhoton B) := by
  have hm := B.mass_pos hH
  have h1 : brandtForm B (unitPhoton B) (unitPhoton B) =
      (B.mass ^ (-(1 / 2 : ℝ))) * ((B.mass ^ (-(1 / 2 : ℝ))) * B.mass) := by
    unfold unitPhoton
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [brandtForm_photon_left B hH, pc_photon]
  rw [h1]; positivity

lemma brandtForm_orth (hH : 0 < B.H) (u : Fin B.H → ℂ) (hu : B.ip (photon B.H) u = 0) :
    brandtForm B u (unitPhoton B) = 0 := by
  unfold unitPhoton
  rw [map_smul, brandtForm_photon_right B hH]
  have : pc B u = 0 := by simp [pc, hu]
  simp [this]

/-- **Hodge hypothesis of the Brandt form.** -/
lemma brandtLevel_hodgeHyp (hH : 0 < B.H) :
    RH.WeilCS.HodgeHyp (brandtForm B) (unitPhoton B) := by
  intro D hD
  have hm := B.mass_pos hH
  unfold unitPhoton at hD
  rw [map_smul, brandtForm_photon_right B hH, smul_eq_mul] at hD
  have hc : (B.mass ^ (-(1 / 2 : ℝ))) ≠ 0 := by positivity
  have hpc : pc B D = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h hc
    · exact h
  rw [brandtForm_apply, hpc]
  have := B.ip_self_re_nonneg D
  simp; linarith


end Forms

section Ops
variable {p : ℕ} (B : BrandtTower p)

/-- A complex matrix acting on `ℂ^H`, as a real-linear map. -/
noncomputable def opR (M : Matrix (Fin B.H) (Fin B.H) ℂ) : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B.H → ℂ) :=
  (Matrix.mulVecLin M).restrictScalars ℝ

lemma opR_apply (M : Matrix (Fin B.H) (Fin B.H) ℂ) (u : Fin B.H → ℂ) : opR B M u = M *ᵥ u := rfl

lemma pc_mulVec (M : Matrix (Fin B.H) (Fin B.H) ℂ) (lam : ℝ)
    (hsa : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v))
    (hph : M *ᵥ photon B.H = (lam : ℂ) • photon B.H) (u : Fin B.H → ℂ) :
    pc B (M *ᵥ u) = lam * pc B u := by
  unfold pc
  rw [← hsa, hph, B.ip_smul_left]; simp

lemma brandtForm_mulVec_left (M : Matrix (Fin B.H) (Fin B.H) ℂ) (lam : ℝ)
    (hsa : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v))
    (hph : M *ᵥ photon B.H = (lam : ℂ) • photon B.H) (u v : Fin B.H → ℂ) :
    brandtForm B (M *ᵥ u) v = brandtForm B u (M *ᵥ v) := by
  rw [brandtForm_apply, brandtForm_apply, hsa, pc_mulVec B M lam hsa hph, pc_mulVec B M lam hsa hph]
  ring

lemma brandtForm_invol (M : Matrix (Fin B.H) (Fin B.H) ℂ)
    (hsa : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v)) (hsq : M * M = 1)
    (hph : M *ᵥ photon B.H = photon B.H) (u v : Fin B.H → ℂ) :
    brandtForm B (M *ᵥ u) (M *ᵥ v) = brandtForm B u v := by
  rw [brandtForm_mulVec_left B M 1 hsa (by simpa using hph), Matrix.mulVec_mulVec, hsq,
    Matrix.one_mulVec]

/-- The `ℝ`-linear functional `u ↦ Re ⟪𝟙, u⟫ / mass`. -/
noncomputable def pcLin : (Fin B.H → ℂ) →ₗ[ℝ] ℝ where
  toFun u := pc B u / B.mass
  map_add' u v := by simp [pc_add, add_div]
  map_smul' c u := by simp [pc_smul, mul_div_assoc]

/-- The photon projection `u ↦ (Re ⟪𝟙, u⟫ / mass) 𝟙`. -/
noncomputable def photonProj : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B.H → ℂ) := (pcLin B).smulRight (photon B.H)

lemma photonProj_apply (u : Fin B.H → ℂ) :
    photonProj B u = (pc B u / B.mass) • photon B.H := rfl

lemma pc_smul_photon (r : ℝ) : pc B (r • photon B.H) = r * B.mass := by
  rw [pc_smul, pc_photon]

lemma brandtForm_photonProj_left (hH : 0 < B.H) (u v : Fin B.H → ℂ) :
    brandtForm B (photonProj B u) v = pc B u * pc B v / B.mass := by
  rw [photonProj_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, brandtForm_photon_left B hH]
  ring

lemma brandtForm_photonProj_selfAdj (hH : 0 < B.H) (u v : Fin B.H → ℂ) :
    brandtForm B (photonProj B u) v = brandtForm B u (photonProj B v) := by
  rw [brandtForm_symm B u, brandtForm_photonProj_left B hH, brandtForm_photonProj_left B hH]; ring

lemma pc_photonProj (hH : 0 < B.H) (u : Fin B.H → ℂ) : pc B (photonProj B u) = pc B u := by
  have hm := B.mass_pos hH
  rw [photonProj_apply, pc_smul, pc_photon]; field_simp

lemma photonProj_photon (hH : 0 < B.H) : photonProj B (photon B.H) = photon B.H := by
  have hm := B.mass_pos hH
  rw [photonProj_apply, pc_photon, div_self hm.ne', one_smul]

lemma photonProj_eq (hH : 0 < B.H) (u : Fin B.H → ℂ) :
    photonProj B u = brandtForm B u (unitPhoton B) • unitPhoton B := by
  have hm := B.mass_pos hH
  unfold unitPhoton
  rw [map_smul, brandtForm_photon_right B hH, smul_smul, photonProj_apply, smul_eq_mul]
  congr 1
  have h2 : (B.mass ^ (-(1 / 2 : ℝ))) * (B.mass ^ (-(1 / 2 : ℝ))) = B.mass⁻¹ := by
    rw [← Real.rpow_add hm]; norm_num [Real.rpow_neg_one]
  calc pc B u / B.mass = pc B u * (B.mass ^ (-(1 / 2 : ℝ)) * B.mass ^ (-(1 / 2 : ℝ))) := by rw [h2]; field_simp
    _ = _ := by ring

/-- The Hecke operator of the natural Hodge level at the prime `ℓ`: the Brandt matrix `T ℓ`, and at the level prime
`p` the Atkin–Lehner involution `T p` plus `p` times the photon projection, which carries the photon eigenvalue
`p + 1` like every other prime. -/
noncomputable def heckeHat (ℓ : ℕ) : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B.H → ℂ) :=
  opR B (B.T ℓ) + (if ℓ = p then (p : ℝ) • photonProj B else 0)

include B in
lemma coprime_of_prime_ne {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≠ p) : Nat.Coprime ℓ p :=
  (Nat.coprime_primes hℓ B.level_prime).2 h

lemma T_selfAdj (n : ℕ) (u v : Fin B.H → ℂ) : B.ip (B.T n *ᵥ u) v = B.ip u (B.T n *ᵥ v) :=
  B.ip_mulVec_left n u v

lemma T_photon_real {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≠ p) :
    B.T ℓ *ᵥ photon B.H = (((ℓ : ℝ) + 1 : ℝ) : ℂ) • photon B.H := by
  rw [B.T_photon ℓ hℓ (coprime_of_prime_ne B hℓ h)]; push_cast; rfl

lemma T_level_photon_real : B.T p *ᵥ photon B.H = ((1 : ℝ) : ℂ) • photon B.H := by
  rw [B.photon_level]; simp

lemma heckeHat_selfAdj (hH : 0 < B.H) {ℓ : ℕ} (hℓ : ℓ.Prime) (a b : Fin B.H → ℂ) :
    brandtForm B (heckeHat B ℓ a) b = brandtForm B a (heckeHat B ℓ b) := by
  by_cases h : ℓ = p
  · subst h
    simp only [heckeHat, if_true, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, opR_apply]
    rw [brandtForm_mulVec_left B (B.T ℓ) 1 (T_selfAdj B ℓ) (T_level_photon_real B),
      brandtForm_photonProj_selfAdj B hH]
  · simp only [heckeHat, h, if_false, add_zero, opR_apply]
    exact brandtForm_mulVec_left B (B.T ℓ) _ (T_selfAdj B ℓ) (T_photon_real B hℓ h) a b

lemma heckeHat_F (ℓ : ℕ) (a : Fin B.H → ℂ) :
    heckeHat B ℓ (opR B (B.T p) a) = opR B (B.T p) (heckeHat B ℓ a) := by
  have hF : ∀ r : ℝ, B.T p *ᵥ (r • photon B.H) = r • photon B.H := by
    intro r; rw [Matrix.mulVec_smul, B.photon_level]
  have hpcF : pc B (B.T p *ᵥ a) = pc B a := by
    simpa using pc_mulVec B (B.T p) 1 (T_selfAdj B p) (T_level_photon_real B) a
  by_cases h : ℓ = p
  · subst h
    simp only [heckeHat, if_true, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, opR_apply,
      photonProj_apply, hpcF, Matrix.mulVec_mulVec]
    rw [B.photon_level]
  · simp only [heckeHat, h, if_false, add_zero, opR_apply, Matrix.mulVec_mulVec]
    rw [← B.T_level_comm ℓ]

lemma heckeHat_photon (hH : 0 < B.H) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    heckeHat B ℓ (photon B.H) = ((ℓ : ℝ) + 1) • photon B.H := by
  by_cases h : ℓ = p
  · subst h
    simp only [heckeHat, if_true, LinearMap.add_apply, LinearMap.smul_apply, opR_apply,
      photonProj_photon B hH, T_level_photon_real B, real_smul_vec]
    rw [← add_smul]; push_cast; ring_nf
  · simp only [heckeHat, h, if_false, add_zero, opR_apply, T_photon_real B hℓ h, real_smul_vec]

lemma heckeHat_H (hH : 0 < B.H) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    heckeHat B ℓ (unitPhoton B) = ((ℓ : ℝ) + 1) • unitPhoton B := by
  unfold unitPhoton
  rw [map_smul, heckeHat_photon B hH hℓ, smul_comm]

end Ops

section Pencil
variable {p : ℕ} (B : BrandtTower p)

/-- Real vectors of the Brandt module, as complex vectors. -/
def toC (u : Fin B.H → ℝ) : Fin B.H → ℂ := fun i => (u i : ℂ)

lemma toC_add (u v : Fin B.H → ℝ) : toC B (u + v) = toC B u + toC B v := by
  funext i; simp [toC]

lemma toC_smul (c : ℝ) (u : Fin B.H → ℝ) : toC B (c • u) = (c : ℂ) • toC B u := by
  funext i; simp [toC]

/-- The pencil form `-Re pen ℓ` on real vectors of the Brandt module. -/
noncomputable def penForm (ℓ : ℕ) : LinearMap.BilinForm ℝ (Fin B.H → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v => -(B.pen ℓ (toC B u) (toC B v)).re)
    (fun u u' v => by simp only [toC_add, B.pen_add_left, Complex.add_re]; ring)
    (fun c u v => by
      simp only [toC_smul, B.pen_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]; ring)
    (fun u v v' => by simp only [toC_add, B.pen_add_right, Complex.add_re]; ring)
    (fun c u v => by
      simp only [toC_smul, B.pen_smul_right, Complex.re_ofReal_mul]; ring)

lemma penForm_apply (ℓ : ℕ) (u v : Fin B.H → ℝ) :
    penForm B ℓ u v = -(B.pen ℓ (toC B u) (toC B v)).re := rfl

lemma pen_photon_right (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ) :
    B.pen ℓ u (photon B.H) = -(((ℓ : ℂ) - 1) ^ 2) * B.ip u (photon B.H) := by
  have h1 : B.ip (B.T ℓ *ᵥ u) (photon B.H) = ((ℓ : ℂ) + 1) * B.ip u (photon B.H) := by
    rw [B.ip_mulVec_left, B.T_photon ℓ hℓ hℓp, B.ip_smul_right]
  unfold BrandtTower.pen
  rw [B.T_photon ℓ hℓ hℓp, B.ip_smul_right, h1]
  ring

/-- **The Hodge hypothesis of the pencil form of a Brandt level.**  On the real vectors of the Brandt module at a prime
`ℓ` prime to the level, the form `-Re pen ℓ` has the all-ones photon as a positive class and is non-positive on its
orthogonal complement. -/
theorem pencilLevel_hodgeHyp (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    RH.WeilCS.HodgeHyp (penForm B ℓ) (fun _ => (1 : ℝ)) := by
  intro D hD
  have hph : toC B (fun _ => (1 : ℝ)) = photon B.H := by funext i; simp [toC, photon]
  rw [penForm_apply, hph, pen_photon_right B ℓ hℓ hℓp] at hD
  have hipre : (B.ip (toC B D) (photon B.H)).im = 0 := by
    simp [BrandtTower.ip_def, toC, photon, Complex.im_sum, Complex.mul_im]
  have hne : ((ℓ : ℝ) - 1) ^ 2 ≠ 0 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    nlinarith
  have hre : (B.ip (toC B D) (photon B.H)).re = 0 := by
    have h2 : (-(((ℓ : ℂ) - 1) ^ 2) * B.ip (toC B D) (photon B.H)).re =
        -(((ℓ : ℝ) - 1) ^ 2) * (B.ip (toC B D) (photon B.H)).re := by
      have : (-(((ℓ : ℂ) - 1) ^ 2)) = ((-(((ℓ : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [h2] at hD
    have : ((ℓ : ℝ) - 1) ^ 2 * (B.ip (toC B D) (photon B.H)).re = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  have hip0 : B.ip (photon B.H) (toC B D) = 0 := by
    rw [← B.ip_conj]
    apply Complex.ext <;> simp [hre, hipre]
  have := B.pen_cusp_nonneg ℓ hℓ hℓp (toC B D) hip0
  rw [penForm_apply]; linarith

end Pencil

section Fibre
variable {p : ℕ}

/-- **A degeneracy (forgetful) map between two Brandt levels of the same prime level**, in the matrix form of FLT's
two laws: a map `pr` from the finer class set to the coarser one, of constant index `d`, with the fibre-mass formula
`Σ_{pr j = i} 1/w'_j = d / w_i` and the Hecke law `Σ_{pr j' = i} T'_ℓ[j, j'] = T_ℓ[pr j, i]`. -/
structure FibreMap (B' B : BrandtTower p) where
  pr : Fin B'.H → Fin B.H
  d : ℝ
  d_pos : 0 < d
  fibre_mass : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => pr j = i), (B'.weight j)⁻¹ = d * (B.weight i)⁻¹
  hecke_sum : ∀ ℓ : ℕ, ℓ.Prime → ∀ (j : Fin B'.H) (i : Fin B.H),
    ∑ j' ∈ Finset.univ.filter (fun j' => pr j' = i), B'.T ℓ j j' = B.T ℓ (pr j) i

namespace FibreMap
variable {B' B : BrandtTower p} (F : FibreMap B' B)

/-- Pull back along the forgetful map, scaled by `d^{-1/2}`. -/
noncomputable def ι : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B'.H → ℂ) :=
  (F.d ^ (-(1 / 2 : ℝ))) • LinearMap.funLeft ℝ ℂ F.pr

lemma ι_apply (u : Fin B.H → ℂ) (j : Fin B'.H) : F.ι u j = ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * u (F.pr j) := by
  simp [ι, LinearMap.funLeft_apply, Complex.real_smul]

lemma sum_fibre (f : Fin B.H → ℂ) :
    ∑ j, f (F.pr j) * (((B'.weight j)⁻¹ : ℝ) : ℂ) = ((F.d : ℝ) : ℂ) * ∑ i, f i * (((B.weight i)⁻¹ : ℝ) : ℂ) := by
  rw [← Finset.sum_fiberwise Finset.univ F.pr]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j ∈ Finset.univ.filter (fun j => F.pr j = i), f (F.pr j) * (((B'.weight j)⁻¹ : ℝ) : ℂ) =
      f i * (((B'.weight j)⁻¹ : ℝ) : ℂ) := by
    intro j hj; rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have h := F.fibre_mass i
  have h' : ∑ j ∈ Finset.univ.filter (fun j => F.pr j = i), (((B'.weight j)⁻¹ : ℝ) : ℂ) =
      ((F.d * (B.weight i)⁻¹ : ℝ) : ℂ) := by
    rw [← h]; push_cast; rfl
  rw [h']; push_cast; ring

lemma ip_ι (a b : Fin B.H → ℂ) : B'.ip (F.ι a) (F.ι b) = B.ip a b := by
  have hc : ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (F.d : ℂ) = 1 := by
    have hd := F.d_pos
    have : F.d ^ (-(1 / 2 : ℝ)) * F.d ^ (-(1 / 2 : ℝ)) * F.d = 1 := by
      rw [← Real.rpow_add hd, show (-(1 / 2 : ℝ)) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
      field_simp
    exact_mod_cast this
  simp only [BrandtTower.ip_def, ι_apply, map_mul, Complex.conj_ofReal]
  have := F.sum_fibre (fun i => (starRingEnd ℂ) (a i) * b i)
  calc _ = ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑ j, (starRingEnd ℂ) (a (F.pr j)) * b (F.pr j) * (((B'.weight j)⁻¹ : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ = _ := by
        rw [this, ← mul_assoc, hc]; simp [mul_assoc]


lemma mass_eq : B'.mass = F.d * B.mass := by
  have h := F.sum_fibre (fun _ => (1 : ℂ))
  simp only [one_mul] at h
  unfold BrandtTower.mass
  exact_mod_cast h

lemma ι_photon : F.ι (photon B.H) = (F.d ^ (-(1 / 2 : ℝ))) • photon B'.H := by
  funext j; simp [ι_apply, photon, Complex.real_smul]

lemma pc_ι (a : Fin B.H → ℂ) : pc B' (F.ι a) = F.d ^ (1 / 2 : ℝ) * pc B a := by
  have hd := F.d_pos
  have h1 : (photon B'.H : Fin B'.H → ℂ) = (F.d ^ (1 / 2 : ℝ)) • F.ι (photon B.H) := by
    rw [ι_photon, smul_smul, ← Real.rpow_add hd]; norm_num
  unfold pc
  rw [h1, ip_rsmul_left B', F.ip_ι]
  simp

lemma brandtForm_ι (hH : 0 < B.H) (a b : Fin B.H → ℂ) :
    brandtForm B' (F.ι a) (F.ι b) = brandtForm B a b := by
  have hd := F.d_pos
  have hm := B.mass_pos hH
  rw [brandtForm_apply, brandtForm_apply, F.ip_ι, F.pc_ι, F.pc_ι, F.mass_eq]
  have h2 : F.d ^ (1 / 2 : ℝ) * F.d ^ (1 / 2 : ℝ) = F.d := by
    rw [← Real.rpow_add hd]; norm_num
  field_simp
  have h3 : (F.d ^ (1 / 2 : ℝ)) ^ 2 = F.d := by rw [pow_two]; exact h2
  rw [h3]; ring

lemma ι_unitPhoton (hH : 0 < B.H) : F.ι (unitPhoton B) = unitPhoton B' := by
  have hd := F.d_pos
  have hm := B.mass_pos hH
  unfold unitPhoton
  rw [map_smul, ι_photon, smul_smul, F.mass_eq, Real.mul_rpow hd.le hm.le, mul_comm]

lemma ι_mulVec (ℓ : ℕ) (hℓ : ℓ.Prime) (u : Fin B.H → ℂ) :
    F.ι (B.T ℓ *ᵥ u) = B'.T ℓ *ᵥ F.ι u := by
  funext j
  have h1 : F.ι (B.T ℓ *ᵥ u) j =
      ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ i, B.T ℓ (F.pr j) i * u i := by
    rw [ι_apply]; rfl
  have h2 : (B'.T ℓ *ᵥ F.ι u) j =
      ∑ j', B'.T ℓ j j' * (((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * u (F.pr j')) := by
    simp only [Matrix.mulVec, dotProduct, ι_apply]
  rw [h1, h2]
  have h3 : ∀ j', B'.T ℓ j j' * (((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * u (F.pr j')) =
      ((F.d ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (B'.T ℓ j j' * u (F.pr j')) := fun j' => by ring
  simp only [h3]
  rw [← Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ F.pr (fun j' => B'.T ℓ j j' * u (F.pr j'))]
  congr 1
  symm
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : ∀ j' ∈ Finset.univ.filter (fun j' => F.pr j' = i), B'.T ℓ j j' * u (F.pr j') =
      B'.T ℓ j j' * u i := by
    intro j' hj'; rw [(Finset.mem_filter.mp hj').2]
  rw [Finset.sum_congr rfl h4, ← Finset.sum_mul, F.hecke_sum ℓ hℓ j i]

end FibreMap
end Fibre

section Tower
open RH.Thesis RH.NaturalHodge

/-- **An Eichler Gram realisation of the photon-free windows on a tower of Brandt levels.**  A prime `p` and, for
every scale `x`, a Brandt tower `B x` at level `p`; a linear window map `v x` into the Brandt module whose Gram form
`Re ⟪v g, v g⟫` is the truncated Weil form on every photon-free window `g` at level `x`, with `v g` a cusp vector,
fixed by the Atkin–Lehner involution `T p`, intertwining the symmetrised prime translation `heckeW ℓ` with the Brandt
matrix `T ℓ` at every prime `ℓ`; and scaling maps `ι x y` between the Brandt modules, functorial, isometric for the
photon-reflected Eichler form `brandtForm`, carrying the unit photon to the unit photon, `v x` to `v y`, and commuting
with every `T ℓ`. -/
structure WindowRealisationTower where
  p : ℕ
  B : ℝ → BrandtTower p
  H_pos : ∀ x : ℝ, 1 < x → 0 < (B x).H
  v : ∀ x : ℝ, (ℝ → ℝ) →ₗ[ℝ] (Fin (B x).H → ℂ)
  v_cusp : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (B x).ip (BrandtTower.photon (B x).H) (v x g) = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ((B x).ip (v x g) (v x g)).re
  fricke_fixed : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (B x).T p *ᵥ v x g = v x g
  hecke : ∀ x : ℝ, 1 < x → ∀ ℓ : ℕ, ℓ.Prime → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    IsWindow x (heckeW ℓ g) → v x (heckeW ℓ g) = (B x).T ℓ *ᵥ v x g
  ι : ∀ x y : ℝ, (Fin (B x).H → ℂ) →ₗ[ℝ] (Fin (B y).H → ℂ)
  ι_id : ∀ (x : ℝ) (u : Fin (B x).H → ℂ), ι x x u = u
  ι_comp : ∀ x y z : ℝ, 1 < x → x ≤ y → y ≤ z → ∀ u, ι y z (ι x y u) = ι x z u
  ι_B : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ a b, brandtForm (B y) (ι x y a) (ι x y b) = brandtForm (B x) a b
  ι_H : ∀ x y : ℝ, 1 < x → x ≤ y → ι x y (unitPhoton (B x)) = unitPhoton (B y)
  ι_U : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ι x y (v x g) = v y g
  ι_T : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ ℓ : ℕ, ℓ.Prime → ∀ u, ι x y ((B x).T ℓ *ᵥ u) = (B y).T ℓ *ᵥ ι x y u

/-- The open input of the natural Hodge route: a window realisation on a tower of Brandt levels exists. -/
def windowRealisation_tower_statement : Prop := Nonempty WindowRealisationTower

lemma frickeW_eq_of_window (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) : frickeW g = g := by
  funext w; exact hg.even w

namespace WindowRealisationTower
variable (R : WindowRealisationTower)

lemma pc_v (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    pc (R.B x) (R.v x g) = 0 := by
  simp [pc, R.v_cusp x hx g hg hM]

lemma photonProj_v (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    photonProj (R.B x) (R.v x g) = 0 := by
  rw [photonProj_apply, R.pc_v x hx g hg hM]; simp

lemma heckeHat_v (x : ℝ) (hx : 1 < x) (ℓ : ℕ) (g : ℝ → ℝ) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    heckeHat (R.B x) ℓ (R.v x g) = (R.B x).T ℓ *ᵥ R.v x g := by
  simp only [heckeHat, LinearMap.add_apply, opR_apply]
  split_ifs
  · simp [R.photonProj_v x hx g hg hM]
  · simp

lemma ι_photonProj (x y : ℝ) (hx : 1 < x) (hxy : x ≤ y) (u : Fin (R.B x).H → ℂ) :
    R.ι x y (photonProj (R.B x) u) = photonProj (R.B y) (R.ι x y u) := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  rw [photonProj_eq _ (R.H_pos x hx), photonProj_eq _ (R.H_pos y hy), map_smul, R.ι_H x y hx hxy]
  congr 1
  rw [← R.ι_H x y hx hxy, R.ι_B x y hx hxy]

end WindowRealisationTower


/-- **An Eichler Gram realisation on Brandt levels is a natural Hodge realisation.**  The level `x` is the Brandt module
`ℂ^H` with the photon-reflected Eichler form, the unit photon, the window map `v x`, the Atkin–Lehner involution `T p`
as Fricke, the Brandt matrices as Hecke operators (at the level prime `T p` plus `p` times the photon projection), and
the scaling maps `ι`. -/
noncomputable def eichlerGram_gives_naturalHodge (R : WindowRealisationTower) : NaturalHodgeRealisation where
  N x := Fin (R.B x).H → ℂ
  acg x := inferInstance
  mod x := inferInstance
  B x := brandtForm (R.B x)
  H x := unitPhoton (R.B x)
  U x := R.v x
  symm x _ a b := brandtForm_symm (R.B x) a b
  pos x hx := brandtForm_unit_pos (R.B x) (R.H_pos x hx)
  orth x hx g hg hM := brandtForm_orth (R.B x) (R.H_pos x hx) _ (R.v_cusp x hx g hg hM)
  weil_eq x hx g hg hM := by
    have h0 := R.pc_v x hx g hg hM
    rw [R.weil_eq x hx g hg hM, brandtForm_apply, h0]; simp
  hodge x hx := brandtLevel_hodgeHyp (R.B x) (R.H_pos x hx)
  nat :=
    { F := fun x => opR (R.B x) ((R.B x).T R.p)
      F_invol := fun x u => by
        simp only [opR_apply, Matrix.mulVec_mulVec, (R.B x).T_level_sq, Matrix.one_mulVec]
      F_isom := fun x hx a b =>
        brandtForm_invol (R.B x) ((R.B x).T R.p) (T_selfAdj (R.B x) R.p) (R.B x).T_level_sq
          (R.B x).photon_level a b
      F_H := fun x hx => by
        unfold unitPhoton
        simp only [opR_apply]
        rw [real_smul_vec, Matrix.mulVec_smul, (R.B x).photon_level]
      F_U := fun x hx g hg hM => by
        rw [frickeW_eq_of_window x g hg, opR_apply, R.fricke_fixed x hx g hg hM]
      T := fun x ℓ => heckeHat (R.B x) ℓ
      T_selfAdj := fun x hx ℓ hℓ a b => heckeHat_selfAdj (R.B x) (R.H_pos x hx) hℓ a b
      T_F := fun x ℓ _ a => heckeHat_F (R.B x) ℓ a
      T_H := fun x hx ℓ hℓ => heckeHat_H (R.B x) (R.H_pos x hx) hℓ
      T_U := fun x hx ℓ _ g hg hM hw => by
        rw [R.hecke x hx ℓ ‹_› g hg hM hw, R.heckeHat_v x hx ℓ g hg hM]
      ι := fun x y => R.ι x y
      ι_id := R.ι_id
      ι_comp := R.ι_comp
      ι_B := R.ι_B
      ι_H := R.ι_H
      ι_U := R.ι_U
      ι_F := fun x y hx hxy u => by
        simp only [opR_apply]; exact R.ι_T x y hx hxy R.p (R.B x).level_prime u
      ι_T := fun x y hx hxy ℓ hℓ u => by
        simp only [heckeHat, LinearMap.add_apply, opR_apply, map_add]
        rw [R.ι_T x y hx hxy ℓ hℓ u]
        congr 1
        split_ifs
        · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, R.ι_photonProj x y hx hxy]
        · simp }

/-- **Step 16 with the above gives the Riemann Hypothesis.** -/
theorem riemannHypothesis_of_windowRealisation_tower (h : windowRealisation_tower_statement) :
    _root_.RiemannHypothesis := by
  obtain ⟨R⟩ := h
  exact RH.NaturalHodge.rh_of_natural (eichlerGram_gives_naturalHodge R)

end Tower


section Lam1
open scoped Quaternion TensorProduct NumberField Pointwise
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders

structure Lam1BrandtData (m : ℤ) (p : ℕ) where
  level_prime : p.Prime
  H : ℕ
  e : ClassSet (Submodule.finiteIdeleStabilizer (Lam1 m)) ≃ Fin H
  T : ℕ → Matrix (Fin H) (Fin H) ℂ
  T_FLT : ∀ ℓ : ℕ, ℓ.Prime → ∀ i j, T ℓ i j =
    ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam1 m)) (primeHeckeSet (Lam1 m) ℓ)
      (e.symm i) (e.symm j) : ℤ) : ℂ)
  weight : Fin H → ℝ
  weight_FLT : ∀ i, weight i =
    ((classWeight (Submodule.finiteIdeleStabilizer (Lam1 m)) (Lam1 m) (e.symm i) : ℕ+) : ℝ)
  T_one : T 1 = 1
  T_star : ∀ n i j, (starRingEnd ℂ) (T n i j) = T n i j
  T_mul : ∀ a b, Nat.Coprime a b → T (a * b) = T a * T b
  T_rec : ∀ ℓ k, ℓ.Prime → Nat.Coprime ℓ p →
    T (ℓ ^ (k + 2)) = T ℓ * T (ℓ ^ (k + 1)) - ((ℓ : ℝ) : ℂ) • T (ℓ ^ k)
  eichler : ∀ n i j, T n i j * ((weight j : ℝ) : ℂ) = T n j i * ((weight i : ℝ) : ℂ)
  photon_eigen : ∀ n, Nat.Coprime n p →
    T n *ᵥ BrandtTower.photon H = (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) : ℂ) • BrandtTower.photon H
  ramanujan : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∀ w : Fin H → ℂ,
    BrandtTower.eip weight (BrandtTower.photon H) w = 0 →
    ‖BrandtTower.eip weight w (T ℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (BrandtTower.eip weight w w).re
  T_level_sq : T p * T p = 1
  T_level_comm : ∀ n, T p * T n = T n * T p
  T_level_mul : ∀ a, T (p * a) = T p * T a
  photon_level : T p *ᵥ BrandtTower.photon H = BrandtTower.photon H

def brandtTower_of_Lam1 {m : ℤ} {p : ℕ} (D : Lam1BrandtData m p) : BrandtTower p where
  H := D.H
  T := D.T
  T_one := D.T_one
  T_star := D.T_star
  T_mul := D.T_mul
  T_rec := D.T_rec
  weight := D.weight
  weight_pos := fun i => by
    rw [D.weight_FLT]; exact_mod_cast PNat.pos _
  eichler := D.eichler
  photon_eigen := D.photon_eigen
  ramanujan := D.ramanujan
  level_prime := D.level_prime
  T_level_sq := D.T_level_sq
  T_level_comm := D.T_level_comm
  T_level_mul := D.T_level_mul
  photon_level := D.photon_level

end Lam1

end RH.NaturalHodgeWiring
