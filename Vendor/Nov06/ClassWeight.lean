-- VENDORED from intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean@8d421c36 (whole file; commit 8d421c36, FLT's classWeight is |Gamma cap xUx^-1|/2 (classWeight_eq)): the module laid out at Gate A as Plans.Nov06.ClassWeight, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit33. Do not edit; regenerate.
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# FLT's `classWeight` is the stabiliser of `fibre_mass_vendored` (2026-11-06)

Tom: "Yes, classWeight". `fibre_mass_vendored` (`FibreMass.lean`) is stated with the stabilisers `Γ ∩ x U x⁻¹`, `Γ` the diagonal
units, `U = finiteIdeleStabilizer Λ`. FLT weights a class by `classWeight U Λ x = #{units of Λ_{x.out}} / 2`, `Λ_g =
conjByFiniteIdele Λ g`. `card_stab_eq_units_vendored`: for an order (`1 ∈ Λ`, closed under products), `Γ ∩ g U g⁻¹` and the units
of `Λ_g` have the same size (`δ ↦ diag δ`; `mem_conj_iff_vendored`, `mem_stabilizer_of_mem_box_vendored`, `mem_box_of_mem_stabilizer_vendored`,
`box_mul_mem_vendored`, `diag_injective_vendored`). **`classWeight_eq_vendored`**: `classWeight U Λ x = |Γ ∩ x.out U x.out⁻¹| / 2`.
Intake (not built). Pure trio.
-/

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule

namespace RH.FLTLaws

variable {a b : ℚ}


theorem box_mul_mem_vendored {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) {p q : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)}
    (hp : p ∈ finiteAdeleBox Λ) (hq : q ∈ finiteAdeleBox Λ) : p * q ∈ finiteAdeleBox Λ := by
  induction hp using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨z, hz, c, hc, rfl⟩ := hp
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨z', hz', c', hc', rfl⟩ := hq
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact AddSubgroup.subset_closure ⟨z * z', hmul z hz z' hz', c * c', fun v => mul_mem (hc v) (hc' v), rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => convert neg_mem hx using 1; exact mul_neg (α := (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) _ _
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | neg x _ hx => convert neg_mem hx using 1; exact neg_mul (α := (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) _ _

theorem one_mem_box_vendored {Λ : Submodule ℤ ℍ[ℚ, a, b]} (h1 : (1 : ℍ[ℚ, a, b]) ∈ Λ) : (1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ :=
  AddSubgroup.subset_closure ⟨1, h1, 1, fun v => one_mem _, rfl⟩

theorem mem_box_of_mem_stabilizer_vendored {Λ : Submodule ℤ ℍ[ℚ, a, b]} (h1 : (1 : ℍ[ℚ, a, b]) ∈ Λ) {w : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ}
    (hw : w ∈ finiteIdeleStabilizer Λ) : (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ := by
  have : (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * 1 ∈ w • ((finiteAdeleBox Λ : AddSubgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) : Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) :=
    Set.smul_mem_smul_set (one_mem_box_vendored h1)
  rwa [(mem_finiteIdeleStabilizer_iff Λ w).mp hw, mul_one] at this

/-- For the box of an order, a unit stabilises it iff it and its inverse lie in it. -/
theorem mem_stabilizer_of_mem_box_vendored {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ)
    {w : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ} (hw1 : (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ) (hw2 : ((w⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ) :
    w ∈ finiteIdeleStabilizer Λ := by
  rw [mem_finiteIdeleStabilizer_iff]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact box_mul_mem_vendored hmul hw1 hy
  · intro hx
    refine ⟨((w⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * x, box_mul_mem_vendored hmul hw2 hx, ?_⟩
    show (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * (((w⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * x) = x
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Membership in the conjugated order `Λ_g`. -/
theorem mem_conj_iff_vendored (Λ : Submodule ℤ ℍ[ℚ, a, b]) (g : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (z : ℍ[ℚ, a, b]) :
    z ∈ conjByFiniteIdele Λ g ↔
      ((g⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * (z ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ := by
  rw [mem_conjByFiniteIdele_iff, AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, hyz⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.coe_mulRight] at hyz
    rw [← hyz, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
    exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

instance : Nontrivial (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
  (RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ)
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩)).domain_nontrivial

theorem diag_injective_vendored : Function.Injective (finiteIdeleDiagonal ℍ[ℚ, a, b]) := by
  intro d e h
  have h' := congrArg Units.val h
  simp only [val_finiteIdeleDiagonal_apply] at h'
  exact Units.ext (Algebra.TensorProduct.includeLeft_injective (R := ℚ) (S := ℚ)
    (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)).injective h')


/-- The unit of `ℍ` given by an `IsUnitOf` witness. -/
noncomputable def unitOf {Λ : Submodule ℤ ℍ[ℚ, a, b]} {u : ℍ[ℚ, a, b]} (hu : IsUnitOf Λ u) : (ℍ[ℚ, a, b])ˣ :=
  ⟨u, hu.2.choose, hu.2.choose_spec.2.1, hu.2.choose_spec.2.2⟩

@[simp] theorem unitOf_val {Λ : Submodule ℤ ℍ[ℚ, a, b]} {u : ℍ[ℚ, a, b]} (hu : IsUnitOf Λ u) :
    ((unitOf hu : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = u := rfl

/-- **The stabiliser `Γ ∩ g U g⁻¹` is the unit group of the conjugated order `Λ_g`** (as sets of the same size). -/
theorem card_stab_eq_units_vendored (Λ : Submodule ℤ ℍ[ℚ, a, b]) (h1 : (1 : ℍ[ℚ, a, b]) ∈ Λ)
    (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) (g : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) :
    Nat.card ((finiteIdeleDiagonal ℍ[ℚ, a, b]).range ⊓
        (finiteIdeleStabilizer Λ).map (MulAut.conj g).toMonoidHom : Subgroup ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) =
      Nat.card {u : ℍ[ℚ, a, b] // IsUnitOf (conjByFiniteIdele Λ g) u} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨finiteIdeleDiagonal _ (unitOf u.2), ?_, ?_⟩) ⟨?_, ?_⟩)
  · exact MonoidHom.mem_range.mpr ⟨_, rfl⟩
  · refine ⟨g⁻¹ * finiteIdeleDiagonal _ (unitOf u.2) * g, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    apply mem_stabilizer_of_mem_box_vendored hmul
    · have := (mem_conj_iff_vendored Λ g u.1).mp u.2.1
      simpa [mul_assoc, unitOf_val] using this
    · have hv := (mem_conj_iff_vendored Λ g _).mp u.2.2.choose_spec.1
      simp only [mul_inv_rev, inv_inv, Units.val_mul]
      have e : (((finiteIdeleDiagonal ℍ[ℚ, a, b] (unitOf u.2))⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) =
          u.2.2.choose ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ) := by
        rw [← map_inv, val_finiteIdeleDiagonal_apply]; rfl
      rw [e]; simpa [mul_assoc] using hv
  · intro u w huw
    have := diag_injective_vendored (congrArg Subtype.val huw)
    exact Subtype.ext (congrArg Units.val this)
  · rintro ⟨γ, ⟨δ, rfl⟩, ⟨w, hw, hwγ⟩⟩
    have hw' : (MulAut.conj g) w = finiteIdeleDiagonal _ δ := hwγ
    have hδ : ((g⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * ((δ : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) = w := by
      rw [← val_finiteIdeleDiagonal_apply, ← hw']; simp [MulAut.conj_apply, mul_assoc]
    have hδi : ((g⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) *
        (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) = ((w⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
      rw [← val_finiteIdeleDiagonal_apply, map_inv, ← hw']; simp [MulAut.conj_apply, mul_assoc]
    have hu : IsUnitOf (conjByFiniteIdele Λ g) (δ : ℍ[ℚ, a, b]) :=
      ⟨(mem_conj_iff_vendored Λ g _).mpr (hδ ▸ mem_box_of_mem_stabilizer_vendored h1 hw), _,
        (mem_conj_iff_vendored Λ g _).mpr (hδi ▸ mem_box_of_mem_stabilizer_vendored h1 (inv_mem hw)), δ.mul_inv, δ.inv_mul⟩
    refine ⟨⟨δ, hu⟩, Subtype.ext ?_⟩
    show finiteIdeleDiagonal _ (unitOf hu) = finiteIdeleDiagonal _ δ
    congr 1; exact Units.ext rfl

/-- **FLT's `classWeight` is half the size of the stabiliser `Γ ∩ x U x⁻¹`** (at the representative `x.out`). -/
theorem classWeight_eq_vendored (Λ : Submodule ℤ ℍ[ℚ, a, b]) (h1 : (1 : ℍ[ℚ, a, b]) ∈ Λ)
    (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) (x : ClassSet (finiteIdeleStabilizer Λ)) :
    CerednikDrinfeld.classWeight (finiteIdeleStabilizer Λ) Λ x =
      Nat.toPNat' (Nat.card ((finiteIdeleDiagonal ℍ[ℚ, a, b]).range ⊓
        (finiteIdeleStabilizer Λ).map (MulAut.conj x.out).toMonoidHom : Subgroup ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) / 2) := by
  rw [card_stab_eq_units_vendored Λ h1 hmul]; rfl

end RH.FLTLaws
