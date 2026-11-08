import Definitions.Def_QuaternionAlgebra_ClassSetHecke

/-!
# Hecke compatibility of the forgetful map on FLT's class sets (2026-11-06)

Tom: "dude putting a certificate in lean is not proving it in lean", "Yes, prove them", "are you using the FLT". The
transition maps of the `167·N` tower need, for the degeneracy (forgetful) map `ClassSet U' → ClassSet U` of FLT's
quaternionic class sets (`U' ≤ U`, `ClassSet U = Γ \ G / U`, `G` the finite-adelic units, `Γ` the global units):
(1) Hecke compatibility: the level-`U` Hecke count is the fibre sum of the level-`U'` counts; (2) fibre masses.

Here (1) is proved as pure double-coset counting on FLT's own `HeckeIncidence` (the type `heckeKernel` counts), with no
data: `heckeIncidence_forget`, for Hecke sets `S' ⊆ S` (level `U'` and level `U`), under the coset hypotheses `hsep`
(distinct `U'`-cosets of `S'` stay distinct modulo `U`) and `hsurj` (every `U`-coset of `S` meets `S'`).

Open (the part FLT leaves as the hypothesis `ClassSetHeckeLaws`): that `hsub`, `hsep`, `hsurj` hold for
`S' = primeHeckeSet (meetOrder R n) ℓ`, `S = primeHeckeSet R ℓ`, the stabilisers of the two orders, at `ℓ ∤ N` (local
adelic statements at `ℓ`, where the two orders agree); and (2), the fibre-mass formula (orbit–stabiliser) with FLT's
`classWeight`. Intake (not built). Pure trio.
-/

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.FLTLaws

variable {a b : ℚ}

local notation "G" => (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ

/-- **Hecke compatibility of the forgetful map `ClassSet U' → ClassSet U`** (double-coset counting, no data).
Hecke set `S'` at level `U'`, `S` at level `U`. If `S' ⊆ S`, distinct `U'`-cosets of `S'` stay distinct modulo `U`
(`hsep`), and every `U`-coset of `S` meets `S'` (`hsurj`), then the level-`U` Hecke count from `x` to `y` is the sum of
the level-`U'` counts from `x` to the classes above `y`. -/
theorem heckeIncidence_forget (U' U : Subgroup G) (hUU : U' ≤ U) (S' S : Set G) (hsub : S' ⊆ S)
    (hsep : ∀ h ∈ S', ∀ h' ∈ S', (h : G ⧸ U) = h' → (h : G ⧸ U') = h')
    (hsurj : ∀ h ∈ S, ∃ h' ∈ S', (h : G ⧸ U) = h')
    (x : G) (y : ClassSet U) [Fintype (ClassSet U')] [DecidableEq (ClassSet U)]
    [∀ y', Finite (HeckeIncidence U' S' x y')] :
    Nat.card (HeckeIncidence U S x y) =
      ∑ y' : {y' : ClassSet U' // ClassSet.map hUU y' = y}, Nat.card (HeckeIncidence U' S' x y'.1) := by
  let A := {c' : G ⧸ U' // ∃ h ∈ S', (h : G ⧸ U') = c' ∧ ClassSet.mk U (x * h) = y}
  have e1 : A ≃ HeckeIncidence U S x y := by
    refine Equiv.ofBijective (fun c' => ⟨Subgroup.quotientMapOfLE hUU c'.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨h, hh, hc, hy⟩ := c'.2
      exact ⟨h, hsub hh, by rw [← hc]; rfl, hy⟩
    · rintro ⟨c1, h1, hh1, hc1, _⟩ ⟨c2, h2, hh2, hc2, _⟩ hab
      have hv : (Subgroup.quotientMapOfLE hUU c1 : G ⧸ U) = Subgroup.quotientMapOfLE hUU c2 :=
        congrArg Subtype.val hab
      apply Subtype.ext
      show c1 = c2
      rw [← hc1, ← hc2] at hv ⊢
      exact hsep h1 hh1 h2 hh2 (by simpa [Subgroup.quotientMapOfLE_apply_mk] using hv)
    · rintro ⟨c, h, hh, hc, hy⟩
      obtain ⟨h', hh', hq⟩ := hsurj h hh
      obtain ⟨u, hu⟩ : ∃ u : U, h' = h * u := ⟨⟨h⁻¹ * h', QuotientGroup.eq.mp hq⟩, by simp⟩
      have hy' : ClassSet.mk U (x * h') = y := by rw [hu, ← mul_assoc, ClassSet.mk_mul_of_mem _ _ u.2, hy]
      refine ⟨⟨(h' : G ⧸ U'), h', hh', rfl, hy'⟩, Subtype.ext ?_⟩
      show Subgroup.quotientMapOfLE hUU (h' : G ⧸ U') = c
      rw [← hc]; exact hq.symm
  have e2 : (Σ y' : {y' : ClassSet U' // ClassSet.map hUU y' = y}, HeckeIncidence U' S' x y'.1) ≃ A := by
    refine Equiv.ofBijective (fun p => ⟨p.2.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨h, hh, hc, hy⟩ := p.2.2
      refine ⟨h, hh, hc, ?_⟩
      rw [← p.1.2, ← hy]; rfl
    · rintro ⟨⟨y1, hy1⟩, c1, h1, hh1, hc1, hx1⟩ ⟨⟨y2, hy2⟩, c2, h2, hh2, hc2, hx2⟩ hab
      have hc : c1 = c2 := congrArg Subtype.val hab
      subst hc
      have hx1' : ClassSet.mk U' (x * h1) = y1 := hx1
      have hx2' : ClassSet.mk U' (x * h2) = y2 := hx2
      have hq : (h1 : G ⧸ U') = h2 := hc1.trans hc2.symm
      obtain ⟨u, hu⟩ : ∃ u : U', h2 = h1 * u :=
        ⟨⟨h1⁻¹ * h2, QuotientGroup.eq.mp hq⟩, by simp⟩
      have hy : y1 = y2 := by
        rw [← hx1', ← hx2', hu, ← mul_assoc, ClassSet.mk_mul_of_mem _ _ u.2]
      subst hy
      rfl
    · rintro ⟨c, h, hh, hc, hy⟩
      refine ⟨⟨⟨ClassSet.mk U' (x * h), ?_⟩, c, h, hh, hc, rfl⟩, rfl⟩
      rw [← hy]; rfl
  rw [← Nat.card_congr e1, ← Nat.card_congr e2, Nat.card_sigma]

end RH.FLTLaws

#print axioms RH.FLTLaws.heckeIncidence_forget
