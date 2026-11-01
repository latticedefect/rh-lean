-- VENDORED from intake/raw/plans_2026-11-01/cmfrob/CMFrobFixed.lean@536248b (whole file; namespace RH.Thesis.Ricci.CMFrob): the module laid out at Gate A as Plans.Nov01.CMFrobFixed, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit18. Do not edit; regenerate.
import Theorems.Thm_RH_Thesis_Ricci_FLTAtkinLehner_jAUnit_hecke
import Theorems.Thm_RH_Thesis_Ricci_FLTAtkinLehner_jBUnit_hecke
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsEichlerOrder_exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace

/-!
# The CM classes of the two explicit orders are Frobenius-fixed (2026-11-01)

`Lam0 k` (the hexagonal order in `(-3, -(3k+2))_ℚ`, `p = 3k+2`) and `Lam1 k` (the square order in `(-1, -(4k+3))_ℚ`,
`p = 4k+3`) each contain an element `j` of reduced norm `p` normalising the order, so the finite idele `diag(j)` is a
`p`-Hecke operator fixing the trivial class `[1]` (`jAUnit_hecke`, `jBUnit_hecke`). At the ramified prime FLT's
`primeHeckeSet` is a single coset `π U` with `π` normalising `U`
(`IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`), so the `p`-Hecke matrix is the
permutation matrix of `[x] ↦ [x π]`, and its `([1], [1])` entry is `1`. FLT's Cerednik–Drinfeld identification
(`ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`) turns
this into the Frobenius matrix on supersingular places, whose `(y, x)` entry is `1` if Frobenius sends `x` to `y` and
`0` otherwise: Frobenius fixes the supersingular place `e [1]`.

Not proved here: that `e [1]` is the place of `j = 0` (resp. `j = 1728`). That needs FLT's `he` evaluated at the
idele `1` (so `e [1]` is the moduli place of `(X₁, ker ψ)`) and Deuring's step that an endomorphism ring containing a
unit of order 3 (resp. 4) forces `j = 0` (resp. `1728`).
-/

set_option autoImplicit false

open scoped Quaternion TensorProduct NumberField Pointwise
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld

namespace RH.Thesis.Ricci.CMFrob

open RH.Thesis.Ricci.CMOrders RH.Thesis.Ricci.FLTAtkinLehner

/-- **At the ramified prime, a nonempty `p`-Hecke incidence `[1] → [1]` makes the `([1], [1])` entry of FLT's
class-set Hecke matrix equal to `1`** (for an Eichler order in a definite algebra ramified exactly at `q'`). -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_eq_one_vendored {a b : ℚ} {q' : ℕ} (hq' : q'.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt a b q') {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    (hinc : Nonempty (HeckeIncidence (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') 1
      (ClassSet.mk (Submodule.finiteIdeleStabilizer S) 1))) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')
      (ClassSet.mk (Submodule.finiteIdeleStabilizer S) 1) (ClassSet.mk (Submodule.finiteIdeleStabilizer S) 1) = 1 := by
  classical
  obtain ⟨π, -, -, hnorm, -, hset, hmat, -⟩ :=
    IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt hq' hdef hS
  set U := Submodule.finiteIdeleStabilizer S
  rw [hmat, Matrix.of_apply, if_pos]
  obtain ⟨⟨c, h, hh, -, hy⟩⟩ := hinc
  rw [hset] at hh
  obtain ⟨u, hu, rfl⟩ := hh
  rw [one_mul, ClassSet.mk_mul_of_mem _ _ hu] at hy
  -- `[1].out = δ * 1 * u'` with `δ` diagonal and `u' ∈ U`
  obtain ⟨δ, u', hδ, hu', hout⟩ :=
    DoubleCoset.mk_out_eq_mul (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]).range U 1
  obtain ⟨δ', rfl⟩ := MonoidHom.mem_range.mp hδ
  have hconj : π⁻¹ * u' * π ∈ U := by
    rw [hnorm]; simpa [mul_assoc] using hu'
  unfold classSetShift
  rw [show (ClassSet.mk U 1).out = _ from hout, mul_one, mul_assoc, ClassSet.mk_diagonal_mul,
    show u' * π = π * (π⁻¹ * u' * π) by group, ClassSet.mk_mul_of_mem _ _ hconj, hy]

/-- **The `([1], [1])` entry of FLT's `p`-Hecke matrix on the class set of `Lam0 k` is `1`** (`p = 3k+2` an odd
prime, the algebra `(-3, -(3k+2))_ℚ` definite and ramified exactly at `p`, `Lam0 k` an Eichler order). -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored (k : ℤ) (p : ℕ) (hp : (p : ℤ) = 3 * k + 2) (hpp : p.Prime)
    (hp2 : p ≠ 2) (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) p) {N : ℕ}
    (hS : IsEichlerOrder (Lam0 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam0 k)) (primeHeckeSet (Lam0 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1) = 1 := by
  obtain ⟨-, -, hinc⟩ := jAUnit_hecke k p hp hpp hp2
  exact classSetHeckeMatrix_primeHeckeSet_one_one_eq_one_vendored hpp hdef hS hinc

/-- **The `([1], [1])` entry of FLT's `p`-Hecke matrix on the class set of `Lam1 k` is `1`** (`p = 4k+3` a prime,
the algebra `(-1, -(4k+3))_ℚ` definite and ramified exactly at `p`, `Lam1 k` an Eichler order). -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_vendored (k : ℤ) (p : ℕ) (hp : (p : ℤ) = 4 * k + 3) (hpp : p.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) p) {N : ℕ}
    (hS : IsEichlerOrder (Lam1 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam1 k)) (primeHeckeSet (Lam1 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 k)) 1) = 1 := by
  obtain ⟨-, -, hinc⟩ := jBUnit_hecke k p hp hpp
  exact classSetHeckeMatrix_primeHeckeSet_one_one_eq_one_vendored hpp hdef hS hinc

section Frobenius

open ModularCurve AlgebraicCurve

/-- **FLT's Frobenius on supersingular places fixes `e c` as soon as the `(c, c)` entry of the `q'`-Hecke matrix is
nonzero**: FLT's datum verbatim (the hypotheses of
`ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`), with
`ssFrobMatrixC`'s `(y, x)` entry `1` if Frobenius sends `x` to `y` and `0` otherwise. -/
theorem frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero_vendored
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (c : ClassSet (Submodule.finiteIdeleStabilizer R))
    (hc : classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R q') c c ≠ 0) :
    frobOnPlacesGeomLevel κ N data hKr (e c).1 = (e c).1 ∧ ssFrobMatrixC q' κ N data hKr (e c) (e c) = 1 := by
  have h := ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace
    q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr c c
  rw [← h] at hc
  unfold ssFrobMatrixC at hc ⊢
  rw [Matrix.of_apply] at hc ⊢
  by_cases hf : frobOnPlacesGeomLevel κ N data hKr (e c).1 = (e c).1
  · exact ⟨hf, if_pos hf⟩
  · exact absurd (if_neg hf) hc

/-- **Frobenius fixes the supersingular place of the CM class of `Lam0 k`** (the hexagonal order, `q' = 3k+2` odd): in FLT's
supersingular setting at the ramified prime `q'`, for any FLT datum whose Eichler order `R` is `Lam0 k`, Frobenius fixes
`e [1]`, and the `(e [1], e [1])` entry of FLT's Frobenius matrix is `1`. -/
theorem frobOnPlacesGeomLevel_fixed_Lam0_vendored (k : ℤ)
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] (hq' : (q' : ℤ) = 3 * k + 2) (hq'2 : q' ≠ 2)
    [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) q')
    (Λ₁ : Submodule ℤ (BA k)) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* (BA k))
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set (BA k)))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ (BA k)) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (BA k)ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ (BA k)) : Set (BA k)) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ (BA k)) : Set (BA k)) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hRL : R = Lam0 k) :
    frobOnPlacesGeomLevel κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 =
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 ∧
      ssFrobMatrixC q' κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1))
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)) = 1 := by
  have hS : IsEichlerOrder R N := ⟨Λ₁, _, hΛ₁, hm, hR, hRN⟩
  refine frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero_vendored q' X₁ hss _ _ hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm
    R hR hRN e he data hKr _ ?_
  subst hRL
  rw [classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored k q' hq' (Fact.out) hq'2 hdef hS]
  exact one_ne_zero

/-- **Frobenius fixes the supersingular place of the CM class of `Lam1 k`** (the square order, `q' = 4k+3`): in FLT's
supersingular setting at the ramified prime `q'`, for any FLT datum whose Eichler order `R` is `Lam1 k`, Frobenius fixes
`e [1]`, and the `(e [1], e [1])` entry of FLT's Frobenius matrix is `1`. -/
theorem frobOnPlacesGeomLevel_fixed_Lam1_vendored (k : ℤ)
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] (hq' : (q' : ℤ) = 4 * k + 3)
    [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) q')
    (Λ₁ : Submodule ℤ (BB k)) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* (BB k))
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set (BB k)))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ (BB k)) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (BB k)ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ (BB k)) : Set (BB k)) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ (BB k)) : Set (BB k)) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hRL : R = Lam1 k) :
    frobOnPlacesGeomLevel κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 =
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 ∧
      ssFrobMatrixC q' κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1))
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)) = 1 := by
  have hS : IsEichlerOrder R N := ⟨Λ₁, _, hΛ₁, hm, hR, hRN⟩
  refine frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero_vendored q' X₁ hss _ _ hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm
    R hR hRN e he data hKr _ ?_
  subst hRL
  rw [classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_vendored k q' hq' (Fact.out) hdef hS]
  exact one_ne_zero

end Frobenius

end RH.Thesis.Ricci.CMFrob
