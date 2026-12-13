-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/IndexTwo.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: IndexTwo): the module laid out at Gate A as Plans.Dec12.IndexTwo, minus the
-- declarations frozen in ['Def_U64_IndexTwo'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec12.UnitaryTransfer
import Definitions.Def_U64_IndexTwo
import Definitions.Def_U64_UnitaryTransfer

/-!
# The index-2 extension

The second half of the descent hypothesis `QuadraticDescent`: a representation of `Gal(ℚ̄/ℚ(√-D))` extends to one of
`Gal(ℚ̄/ℚ)`. The group theory: a homomorphism `ρ` on an index-2 subgroup `H`, and `B` with `ρ(g₀ h g₀⁻¹) = B ρ(h) B⁻¹`
and `B² = ρ(g₀²)` for some `g₀ ∉ H`, extend to `ρ̃` on the whole group with `ρ̃(g₀) = B` (`extendIndexTwo`); it is
continuous when `H` is open and `ρ` is (`continuous_extendIndexTwo`). For `H = Gal(ℚ̄/ℚ(√-D))`, `H` has index 2
(`index_galE`: the orbit of `√-D` is `{±√-D}`, since `-D` is not a square in `ℚ`) and is open (`isOpen_galE`).

What this does not do: produce `B` from `ρ` (for `ρ` with conjugation-invariant traces, trace-conjugacy and Schur's lemma
give it), and choose between `ρ̃` and its twist by the sign of `Gal(ℚ̄/ℚ)/Gal(ℚ̄/ℚ(√-D))` so that the traces at the
primes inert in `ℚ(√-D)` are the right ones.
-/

open scoped Classical

namespace RH.GluedGenus

section General

variable {G : Type*} [Group G] {H : Subgroup G} {M : Type*} [Group M]
















theorem extendIndexTwo_apply_vendored (hH : H.index = 2) {g0 : G} (hg0 : g0 ∉ H) (ρ : H →* M) (B : M) hconj hsq (g : G) :
    extendIndexTwo hH hg0 ρ B hconj hsq g =
      if g ∈ H then extendOne ρ g else extendOne ρ (g * g0⁻¹) * B := rfl

/-- The extension restricts to `ρ` on `H`. -/
theorem extendIndexTwo_of_mem_vendored (hH : H.index = 2) {g0 : G} (hg0 : g0 ∉ H) (ρ : H →* M) (B : M) hconj hsq
    (h : H) : extendIndexTwo hH hg0 ρ B hconj hsq h = ρ h := by
  simp [extendIndexTwo_apply_vendored, h.2, extendOne_of_mem ρ h.2]

/-- The extension sends `g₀` to `B`. -/
theorem extendIndexTwo_g0_vendored (hH : H.index = 2) {g0 : G} (hg0 : g0 ∉ H) (ρ : H →* M) (B : M) hconj hsq :
    extendIndexTwo hH hg0 ρ B hconj hsq g0 = B := by
  simp only [extendIndexTwo_apply_vendored, hg0, if_false, mul_inv_cancel, extendOne_of_mem ρ H.one_mem]
  rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one, one_mul]

/-- **Continuity of the extension**, measured through any `φ : M →* N` into a topological monoid: if `H` is open and
`φ ∘ ρ` is continuous, so is `φ ∘ ρ̃`. -/
theorem continuous_extendIndexTwo_vendored [TopologicalSpace G] [IsTopologicalGroup G] {N : Type*} [Monoid N]
    [TopologicalSpace N] [ContinuousMul N] (φ : M →* N) (hH : H.index = 2) (hopen : IsOpen (H : Set G)) {g0 : G}
    (hg0 : g0 ∉ H) (ρ : H →* M) (B : M) hconj hsq (hρ : Continuous fun h : H => φ (ρ h)) :
    Continuous fun g => φ (extendIndexTwo hH hg0 ρ B hconj hsq g) := by
  have hclosed : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hopen
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ H
  · refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hg)
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : (H : Set G) => φ (ρ ⟨x.1, x.2⟩) := hρ.comp (continuous_subtype_val.subtype_mk _)
    convert this using 1
    funext x
    have hx : x.1 ∈ H := x.2
    simp [extendIndexTwo_apply_vendored, hx, extendOne_of_mem ρ hx]
  · refine ContinuousOn.continuousAt ?_ (hclosed.isOpen_compl.mem_nhds hg)
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : ((H : Set G)ᶜ : Set G) =>
        φ (ρ ⟨x.1 * g0⁻¹, mul_inv_mem_of_not_mem hH x.2 hg0⟩) * φ B :=
      (hρ.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)).mul continuous_const
    convert this using 1
    funext x
    have hx : x.1 ∉ H := x.2
    simp [extendIndexTwo_apply_vendored, hx, extendOne_of_mem ρ (mul_inv_mem_of_not_mem hH hx hg0)]

end General

/-! ## `Gal(ℚ̄/ℚ(√-D))` has index 2 and is open -/

open MulAction in
/-- For `x² = -D`, `D > 0`, in an algebraic closure `L` of `ℚ`, the stabilizer of `x` in `Gal(L/ℚ)` has index 2: the orbit
of `x` is `{x, -x}`. -/
theorem index_stabilizer_sqrt_neg_vendored {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [IsAlgClosure ℚ L] {D : ℕ}
    (hD : 0 < D) {x : L} (hx : x ^ 2 = -(D : L)) : (stabilizer Gal(L/ℚ) x).index = 2 := by
  rw [index_stabilizer]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : ((D : ℕ) : L) = 0 := by simpa [eq_comm] using hx
    exact hD.ne' (by exact_mod_cast this)
  have hne : x ≠ -x := by
    intro h
    have : (2 : L) * x = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h2 | h2
    · exact two_ne_zero h2
    · exact hx0 h2
  have hsub : orbit Gal(L/ℚ) x ⊆ {x, -x} := by
    rintro _ ⟨σ, rfl⟩
    show σ • x ∈ ({x, -x} : Set L)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have h1 : (σ • x) ^ 2 = x ^ 2 := by
      rw [AlgEquiv.smul_def, ← map_pow, hx, map_neg, map_natCast]
    have h2 : (σ • x - x) * (σ • x + x) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hneg : -x ∈ orbit Gal(L/ℚ) x := by
    by_contra hn
    have hfix : ∀ σ : Gal(L/ℚ), σ x = x := fun σ => by
      have hm : σ • x ∈ ({x, -x} : Set L) := hsub ⟨σ, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h
      · exact h
      · exact absurd (h ▸ ⟨σ, rfl⟩ : -x ∈ orbit Gal(L/ℚ) x) hn
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_bot_iff_fixed x).2 hfix
    have hq' : algebraMap ℚ L q = x := hq
    have h3 : algebraMap ℚ L (q ^ 2 + D) = algebraMap ℚ L 0 := by
      rw [map_add, map_pow, hq', hx, map_natCast, map_zero]; ring
    have h0 : q ^ 2 + D = 0 := FaithfulSMul.algebraMap_injective ℚ L h3
    have : (0 : ℚ) < q ^ 2 + D := by positivity
    linarith
  have heq : orbit Gal(L/ℚ) x = {x, -x} :=
    Set.Subset.antisymm hsub (Set.insert_subset_iff.2 ⟨mem_orbit_self x, Set.singleton_subset_iff.2 hneg⟩)
  rw [heq, Set.ncard_pair hne]

/-- `Gal(ℚ̄/ℚ(√-D))` has index 2 in `Gal(ℚ̄/ℚ)` for `D > 0`. -/
theorem index_galE_vendored {D : ℕ} (hD : 0 < D) : (galE D).index = 2 :=
  @index_stabilizer_sqrt_neg_vendored (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) _ D hD (sqrtNeg D) (sqrtNeg_sq_vendored D)

/-- `Gal(ℚ̄/ℚ(√-D))` is open in `Gal(ℚ̄/ℚ)` (the stabilizer of an algebraic element). -/
theorem isOpen_galE_vendored (D : ℕ) : IsOpen (galE D : Set (Field.absoluteGaloisGroup ℚ)) :=
  stabilizer_isOpen_of_isIntegral (K := ℚ) (L := AlgebraicClosure ℚ) (sqrtNeg D)

/-! ## The extension for the holonomy -/

/-- **A representation of `Gal(ℚ̄/ℚ(√-D))` extends to `Gal(ℚ̄/ℚ)`.** Given a continuous `ρ : Gal(ℚ̄/ℚ(√-D)) →* GL_ι(ℚ̄_ℓ)`
(`ι` any finite index type, with any decidable equality),
an element `g₀` outside it and `B` with `ρ(g₀ h g₀⁻¹) = B ρ(h) B⁻¹` and `B² = ρ(g₀²)`, there is a continuous
`ρ̃ : Gal(ℚ̄/ℚ) →* GL_n(ℚ̄_ℓ)` equal to `ρ` on `Gal(ℚ̄/ℚ(√-D))` with `ρ̃(g₀) = B`. So `ρ̃` has the traces of `ρ` at every
Frobenius element in `Gal(ℚ̄/ℚ(√-D))`. On the proof path it is the extension step of `QuadraticDescent`. -/
theorem exists_extension_galE_vendored {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ D : ℕ} [Fact ℓ.Prime] (hD : 0 < D)
    {g0 : Field.absoluteGaloisGroup ℚ} (hg0 : g0 ∉ galE D) (ρ : galE D →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix ι ι (PadicAlgCl ℓ)))
    (B : Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ))
    (hconj : ∀ h, h ∈ galE D → extendOne ρ (g0 * h * g0⁻¹) = B * extendOne ρ h * B⁻¹)
    (hsq : B * B = extendOne ρ (g0 * g0)) :
    ∃ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup ι (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ' σ : Matrix ι ι (PadicAlgCl ℓ))) ∧
      (∀ h : galE D, ρ' h = ρ h) ∧ ρ' g0 = B :=
  ⟨extendIndexTwo (index_galE_vendored hD) hg0 ρ B hconj hsq,
    continuous_extendIndexTwo_vendored (Units.coeHom _) (index_galE_vendored hD) (isOpen_galE_vendored D) hg0 ρ B hconj hsq hρ,
    extendIndexTwo_of_mem_vendored (index_galE_vendored hD) hg0 ρ B hconj hsq,
    extendIndexTwo_g0_vendored (index_galE_vendored hD) hg0 ρ B hconj hsq⟩

end RH.GluedGenus

#print axioms RH.GluedGenus.extendIndexTwo_of_mem_vendored
#print axioms RH.GluedGenus.extendIndexTwo_g0_vendored
#print axioms RH.GluedGenus.continuous_extendIndexTwo_vendored
#print axioms RH.GluedGenus.index_stabilizer_sqrt_neg_vendored
#print axioms RH.GluedGenus.index_galE_vendored
#print axioms RH.GluedGenus.isOpen_galE_vendored
#print axioms RH.GluedGenus.exists_extension_galE_vendored
