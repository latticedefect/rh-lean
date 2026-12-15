import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_isDualPair_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_eq_ofFiniteIdele_iff
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_diagonal_mul
import Vendor.FLT.Definitions.Def_WeierstrassCurve_KernelIdeal
import Definitions.Def_QuaternionAlgebra_ClassSetHecke

/-!
# Same target, same class

Two nonzero isogenies `χ, χ' : X₁ → W` (rational homomorphisms, the FLT tree's `rationalHomSet`) have kernel ideals in the
same class: if `θ₁(I(χ)) = (d·L_x)*` and `θ₁(I(χ')) = (d'·L_{x'})*`, then `x` and `x'` give the same element of the FLT
tree's `ClassSet`.

* **a global unit moves the class nowhere** (`classSet_mk_eq_of_ofFiniteIdele_eq_smul`): `L_{x'} = g·L_x` with `g ∈ B×`
  gives `[x'] = [x]`;
* **the kernel ideals differ by `σ ∘ χ'`** (`kernelIdeal_mul_eq`): with `σ` dual to `χ` (`σχ = χσ = n`),
  `(ρχ)(σχ') = n·(ρχ')` for every `ρ : W → X₁`;
* **the class** (`classSet_eq_of_kernelIdealSet`): `v = θ₁(σχ')` is a unit of `B`, and `L_{x'} = (n⁻¹ d'⁻¹ v* d)·L_x`.

This is the direction of Deuring's correspondence that the moduli-place form of the Čerednik–Drinfeld matching needs:
a place of `X₀(1)` is the class of every isogeny into its curve.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra IsDedekindDomain NumberField
open scoped Quaternion Pointwise TensorProduct

namespace RH.CdData

section Lattice

variable {a b : ℚ}

/-- **A global unit moves the class nowhere**: `L_{x'} = g·L_x` with `g ∈ B×` gives `[x'] = [x]` in the class set. -/
theorem classSet_mk_eq_of_ofFiniteIdele_eq_smul (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set ℍ[ℚ, a, b]) = ⊤)
    (x x' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (g : (ℍ[ℚ, a, b])ˣ)
    (h : Submodule.ofFiniteIdele Λ x' = g • Submodule.ofFiniteIdele Λ x) :
    ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x' = ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x := by
  rw [← Submodule.ofFiniteIdele_diagonal_mul] at h
  have h2 := (Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hfg hspan x' _).mp h
  refine (DoubleCoset.eq _ _ _ _).mpr ⟨Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] g⁻¹, ⟨g⁻¹, rfl⟩, _, h2, ?_⟩
  rw [map_inv]
  group

end Lattice

section Kernel

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- `(n : End) p = n • p` on the points of a curve. -/
theorem intCast_end_apply {M : Type*} [AddCommGroup M] (n : ℤ) (p : M) : ((n : AddMonoid.End M)) p = n • p := by
  show (n • (1 : AddMonoid.End M)) p = n • p
  rfl

/-- Four maps between two groups with `χ' σ' = n'` and `σ χ = n`: `σ χ' σ' χ = n n'`. -/
theorem dual_comp_comp {X W : Type*} [AddCommGroup X] [AddCommGroup W] (χ χ' : X →+ W) (σ σ' : W →+ X)
    (n n' : ℤ) (h1 : ∀ w, χ' (σ' w) = n' • w) (h2 : ∀ x, σ (χ x) = n • x) (p : X) :
    σ (χ' (σ' (χ p))) = (n * n') • p := by
  rw [h1, map_zsmul, h2, smul_smul, mul_comm]

/-- With `χ σ = n`: `ρ χ σ χ' = n (ρ χ')`. -/
theorem comp_dual_comp {X W : Type*} [AddCommGroup X] [AddCommGroup W] (χ χ' : X →+ W) (σ : W →+ X)
    (ρ : W →+ X) (n : ℤ) (h : ∀ w, χ (σ w) = n • w) (p : X) :
    ρ (χ (σ (χ' p))) = n • ρ (χ' p) := by
  rw [h, map_zsmul]

/-- Solving `v* (d y₀) = c (d' y₁)` for `y₁`: `y₁ = (c⁻¹ d'⁻¹ v* d) y₀`. -/
theorem eq_of_star_mul_eq {a b : ℚ} (v : ℍ[ℚ, a, b]) (c : ℚ) (hc : c ≠ 0) (d d' : (ℍ[ℚ, a, b])ˣ)
    (y₀ y₁ : ℍ[ℚ, a, b]) (h : star v * ((d : ℍ[ℚ, a, b]) * y₀) = algebraMap ℚ _ c * ((d' : ℍ[ℚ, a, b]) * y₁)) :
    y₁ = (algebraMap ℚ _ c⁻¹ * (((d'⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * star v * (d : ℍ[ℚ, a, b]))) * y₀ := by
  calc y₁ = algebraMap ℚ _ c⁻¹ * (algebraMap ℚ _ c * y₁) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    _ = algebraMap ℚ _ c⁻¹ * (((d'⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (star v * ((d : ℍ[ℚ, a, b]) * y₀))) := by
        rw [h, ← mul_assoc ((d'⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) (algebraMap ℚ _ c), ← Algebra.commutes]
        simp only [mul_assoc]
        rw [← mul_assoc ((d'⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) (d' : ℍ[ℚ, a, b]), Units.inv_mul, one_mul]
    _ = _ := by simp only [mul_assoc]

/-- **Same target, same class.** Two nonzero isogenies `χ, χ' : X₁ → W` whose kernel ideals are `(d·L_x)*` and
`(d'·L_{x'})*` under `θ₁` give the same class: `[x'] = [x]`. -/
theorem classSet_eq_of_kernelIdealSet (X₁ W : WeierstrassCurve κ) [X₁.IsElliptic] [W.IsElliptic]
    {a b : ℚ} (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hfg : Λ₁.FG)
    (hspan : Submodule.span ℚ (Λ₁ : Set ℍ[ℚ, a, b]) = ⊤)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (χ χ' : X₁.toAffine.Point →+ W.toAffine.Point)
    (hχ : χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W) (hχ0 : χ ≠ 0)
    (hχ' : χ' ∈ WeierstrassCurve.rationalHomSet κ X₁ W) (hχ'0 : χ' ≠ 0)
    (x x' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (d d' : (ℍ[ℚ, a, b])ˣ)
    (hd : θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
      star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (hd' : θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ' =
      star '' ((d' • Submodule.ofFiniteIdele Λ₁ x' : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b])) :
    ClassSet.mk (Submodule.finiteIdeleStabilizer Λ₁) x' = ClassSet.mk (Submodule.finiteIdeleStabilizer Λ₁) x := by
  classical
  obtain ⟨σ, hσ, n, hn, hdual⟩ := WeierstrassCurve.exists_isDualPair_of_mem_rationalHomSet κ X₁ W hχ hχ0
  obtain ⟨σ', hσ', n', hn', hdual'⟩ := WeierstrassCurve.exists_isDualPair_of_mem_rationalHomSet κ X₁ W hχ' hχ'0
  have memR : ∀ f ∈ WeierstrassCurve.rationalHomSet κ X₁ X₁,
      (f : AddMonoid.End _) ∈ WeierstrassCurve.rationalEndSubring κ X₁ :=
    fun f hf => Subring.subset_closure hf
  let U : WeierstrassCurve.rationalEndSubring κ X₁ := ⟨σ.comp χ', memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ' hσ)⟩
  let U' : WeierstrassCurve.rationalEndSubring κ X₁ := ⟨σ'.comp χ, memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ hσ')⟩
  -- `U U' = U' U = n n'`
  have hUU' : U * U' = ((n * n' : ℤ) : WeierstrassCurve.rationalEndSubring κ X₁) := by
    apply Subtype.ext
    ext p
    rw [SubringClass.coe_intCast, intCast_end_apply]
    exact dual_comp_comp χ χ' σ σ' n n' hdual'.comp_right hdual.comp_left p
  have hU'U : U' * U = ((n * n' : ℤ) : WeierstrassCurve.rationalEndSubring κ X₁) := by
    apply Subtype.ext
    ext p
    rw [SubringClass.coe_intCast, intCast_end_apply, mul_comm n n']
    exact dual_comp_comp χ' χ σ' σ n' n hdual.comp_right hdual'.comp_left p
  -- the kernel ideals differ by `U`
  have hkU : ∀ (ρ : (W.baseChange κ).toAffine.Point →+ (X₁.baseChange κ).toAffine.Point)
      (hρ : ρ ∈ WeierstrassCurve.rationalHomSet κ W X₁),
      (⟨ρ.comp χ, memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ hρ)⟩ :
          WeierstrassCurve.rationalEndSubring κ X₁) * U =
        (n : WeierstrassCurve.rationalEndSubring κ X₁) *
          ⟨ρ.comp χ', memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ' hρ)⟩ := by
    intro ρ hρ
    apply Subtype.ext
    ext p
    exact (comp_dual_comp χ χ' σ ρ n hdual.comp_right p).trans (intCast_end_apply n (ρ (χ' p))).symm
  -- the unit `v = θ₁ U`
  set v := θ₁ U with hvdef
  set w := θ₁ U' with hwdef
  have hnn : ((n * n' : ℤ) : ℚ) ≠ 0 := by
    have : 0 < n * n' := mul_pos hn hn'
    exact_mod_cast this.ne'
  have hvw : v * w = algebraMap ℚ _ ((n * n' : ℤ) : ℚ) := by
    rw [hvdef, hwdef, ← map_mul, hUU', map_intCast, map_intCast]
  have hwv : w * v = algebraMap ℚ _ ((n * n' : ℤ) : ℚ) := by
    rw [hvdef, hwdef, ← map_mul, hU'U, map_intCast, map_intCast]
  have hvunit : IsUnit v := by
    refine ⟨⟨v, w * algebraMap ℚ _ ((n * n' : ℤ) : ℚ)⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, hvw, ← map_mul, mul_inv_cancel₀ hnn, map_one]
    · rw [mul_assoc, Algebra.commutes, ← mul_assoc, hwv, ← map_mul, mul_inv_cancel₀ hnn, map_one]
  -- `v* θ₁(ρχ)* = n θ₁(ρχ')*`
  have hrel : ∀ (ρ : (W.baseChange κ).toAffine.Point →+ (X₁.baseChange κ).toAffine.Point)
      (hρ : ρ ∈ WeierstrassCurve.rationalHomSet κ W X₁),
      star v * star (θ₁ ⟨ρ.comp χ, memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ hρ)⟩) =
        algebraMap ℚ _ (n : ℚ) *
          star (θ₁ ⟨ρ.comp χ', memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ' hρ)⟩) := by
    intro ρ hρ
    rw [← star_mul, hvdef, ← map_mul, hkU ρ hρ, map_mul, map_intCast, star_mul, star_intCast, map_intCast]
    exact (Int.cast_comm n _).symm
  -- membership through the stars
  have hS : ∀ z, z ∈ θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ ↔
      star z ∈ (d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) := by
    intro z
    rw [hd, Set.image_star]
    rfl
  have hS' : ∀ z, z ∈ θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ' ↔
      star z ∈ (d' • Submodule.ofFiniteIdele Λ₁ x' : Submodule ℤ ℍ[ℚ, a, b]) := by
    intro z
    rw [hd', Set.image_star]
    rfl
  have hmem : ∀ (e : (ℍ[ℚ, a, b])ˣ) (M : Submodule ℤ ℍ[ℚ, a, b]) (y : ℍ[ℚ, a, b]),
      y ∈ e • M ↔ ∃ y₀ ∈ M, (e : ℍ[ℚ, a, b]) * y₀ = y := by
    intro e M y
    exact Submodule.mem_smul_pointwise_iff_exists y e M
  have hc : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hg : IsUnit (algebraMap ℚ ℍ[ℚ, a, b] (n : ℚ)⁻¹ *
      (((d'⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * star v * (d : ℍ[ℚ, a, b]))) :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map _).mul
      (((Units.isUnit _).mul hvunit.star).mul (Units.isUnit _))
  apply classSet_mk_eq_of_ofFiniteIdele_eq_smul Λ₁ hfg hspan x x' hg.unit
  ext y'
  rw [hmem, IsUnit.unit_spec]
  constructor
  · intro hy'
    obtain ⟨k', ⟨ρ, hρ, hρk⟩, hk'⟩ := (hS' (star ((d' : ℍ[ℚ, a, b]) * y'))).mpr
      (by rw [star_star]; exact (hmem d' _ _).mpr ⟨y', hy', rfl⟩)
    have hk'eq : k' = ⟨ρ.comp χ', memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ' hρ)⟩ :=
      Subtype.ext hρk
    obtain ⟨y₀, hy₀, hy₀eq⟩ := (hmem d _ _).mp ((hS _).mp
      ⟨⟨ρ.comp χ, memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ hρ)⟩, ⟨ρ, hρ, rfl⟩, rfl⟩)
    have h3 := hrel ρ hρ
    rw [← hk'eq, hk', star_star, ← hy₀eq] at h3
    exact ⟨y₀, hy₀, (eq_of_star_mul_eq v n hc d d' y₀ y' h3).symm⟩
  · rintro ⟨y₀, hy₀, rfl⟩
    obtain ⟨k, ⟨ρ, hρ, hρk⟩, hk⟩ := (hS (star ((d : ℍ[ℚ, a, b]) * y₀))).mpr
      (by rw [star_star]; exact (hmem d _ _).mpr ⟨y₀, hy₀, rfl⟩)
    have hkeq : k = ⟨ρ.comp χ, memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ hρ)⟩ :=
      Subtype.ext hρk
    obtain ⟨y₁, hy₁, hy₁eq⟩ := (hmem d' _ _).mp ((hS' _).mp
      ⟨⟨ρ.comp χ', memR _ (WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W X₁ hχ' hρ)⟩, ⟨ρ, hρ, rfl⟩, rfl⟩)
    have h3 := hrel ρ hρ
    rw [← hkeq, hk, star_star, ← hy₁eq] at h3
    rw [← eq_of_star_mul_eq v n hc d d' y₀ y₁ h3]
    exact hy₁

end Kernel

end RH.CdData
