import Vendor.FLT.Definitions.Def_ModularCurve_KroneckerTransport

/-!
# Kronecker's congruence on the roots: `T_ℓ ≡ Fr + Ver` on points

The Hecke correspondence `T_ℓ` on the `j`-line sends the point `j = a` to the `ℓ + 1` roots of `Φ_ℓ(a, Y)`. At a place of an
algebraically closed field over `ℓ`, with `a` integral there, all those roots are integral, and Kronecker's congruence
`Φ_ℓ(X, Y) ≡ (X^ℓ − Y)(X − Y^ℓ) mod ℓ` (`ModularCurve.KroneckerCongruence`) sends them to `ā^ℓ` once and to the `ℓ`-th
root of `ā` `ℓ` times: the Frobenius image and the Frobenius pullback. This is the congruence relation of Eichler–Shimura
on points, the step between `T_ℓ` in characteristic `0` and `Fr + Ver` in characteristic `ℓ`.
-/

noncomputable section

namespace RH.MixedEichlerShimura

open Polynomial ModularCurve IsLocalRing

section KroneckerRoots

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- A valuation subring is the ring of integers of its own valuation. On the proof path it supplies integrality for
`mem_of_isIntegral`. -/
theorem valuationSubring_integers : A.valuation.Integers A where
  hom_inj := Subtype.val_injective
  map_le_one x := A.valuation_le_one x
  exists_of_le_one r hr := ⟨⟨r, (A.valuation_le_one_iff r).1 hr⟩, rfl⟩

/-- An element of `K` integral over a valuation subring `A` lies in `A`. On the proof path it puts the Hecke neighbours
of an integral point inside the valuation ring, so that they reduce. -/
theorem mem_of_isIntegral {x : K} (hx : IsIntegral A x) : x ∈ A :=
  (A.valuation_le_one_iff x).1 ((valuationSubring_integers A).isIntegral_iff_v_le_one.1 hx)

variable {ℓ : ℕ} [NeZero ℓ] (data : ModularPolynomialData ℓ)

/-- `Φ_ℓ(a, Y)`: the modular polynomial of level `ℓ` with its first variable set to `a`, a polynomial in `Y` over `A`.
Its roots are the `j`-invariants of the `T_ℓ`-neighbours of the point `j = a`. On the proof path it is the fibre of the
Hecke correspondence whose reduction is computed. -/
def kroneckerFibre (a : A) : A[X] :=
  data.Φ.map (eval₂RingHom (Int.castRingHom A) a)

/-- `Φ_ℓ(a, Y)` is monic in `Y`. On the proof path it makes the roots integral and the reduction nonzero. -/
theorem kroneckerFibre_monic (a : A) : (kroneckerFibre A data a).Monic :=
  data.monic.map _

/-- Over an algebraically closed `K`, `Φ_ℓ(a, Y)` splits into linear factors over the valuation ring `A`: every root in
`K` lies in `A`. On the proof path it is the integrality of the Hecke neighbours of an integral point. -/
theorem kroneckerFibre_eq_prod [IsAlgClosed K] (a : A) :
    ∃ M : Multiset A, kroneckerFibre A data a = (M.map fun m => X - C m).prod := by
  set P := kroneckerFibre A data a with hPdef
  have hf : Function.Injective (algebraMap A K) := Subtype.val_injective
  have hPm : P.Monic := kroneckerFibre_monic A data a
  have hQm : (P.map (algebraMap A K)).Monic := hPm.map _
  have hsplit : P.map (algebraMap A K) =
      (((P.map (algebraMap A K)).roots).map fun b => X - C b).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm IsAlgClosed.card_roots_eq_natDegree).symm
  have hroots : ∀ b ∈ (P.map (algebraMap A K)).roots, b ∈ A := by
    intro b hb
    apply mem_of_isIntegral A
    refine ⟨P, hPm, ?_⟩
    have h := (mem_roots hQm.ne_zero).1 hb
    rwa [IsRoot, eval_map] at h
  lift (P.map (algebraMap A K)).roots to Multiset A using hroots with M hM
  refine ⟨M, map_injective _ hf ?_⟩
  rw [hsplit, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun m _ => ?_
  simp

/-- `Φ_ℓ(a, Y)` has as many roots in `A` as its degree. On the proof path it lets the roots be reduced root by root. -/
theorem card_roots_kroneckerFibre [IsAlgClosed K] (a : A) :
    Multiset.card (kroneckerFibre A data a).roots = (kroneckerFibre A data a).natDegree := by
  obtain ⟨M, hM⟩ := kroneckerFibre_eq_prod A data a
  rw [hM, roots_multiset_prod_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card]

/-- **The Hecke neighbours of an integral point are integral.** The roots of `Φ_ℓ(a, Y)` in `K` are the images of its
roots in `A`, with multiplicity. On the proof path it identifies the `T_ℓ`-neighbours in characteristic `0` with the
points that reduce. -/
theorem roots_kroneckerFibre_map [IsAlgClosed K] (a : A) :
    ((kroneckerFibre A data a).map (algebraMap A K)).roots =
      (kroneckerFibre A data a).roots.map (algebraMap A K) :=
  (roots_map_of_injective_of_card_eq_natDegree Subtype.val_injective (card_roots_kroneckerFibre A data a)).symm

variable [Fact ℓ.Prime] [CharP (ResidueField A) ℓ]

/-- **Kronecker's congruence at a point.** Reduced to the residue field of `A`, which has characteristic `ℓ`,
`Φ_ℓ(a, Y)` is `(ā^ℓ − Y)(ā − Y^ℓ)`. On the proof path it is where Kronecker's congruence enters the fibre. -/
theorem map_residue_kroneckerFibre (hKr : KroneckerCongruence ℓ data) (a : A) :
    (kroneckerFibre A data a).map (residue A) =
      (C (residue A a ^ ℓ) - X) * (C (residue A a) - X ^ ℓ) := by
  have h1 : (residue A).comp (eval₂RingHom (Int.castRingHom A) a) =
      (eval₂RingHom (ZMod.castHom (dvd_refl ℓ) (ResidueField A)) (residue A a)).comp
        (mapRingHom (Int.castRingHom (ZMod ℓ))) := by
    apply Polynomial.ringHom_ext
    · intro n
      simp
    · simp
  have h2 : data.Φ.map (mapRingHom (Int.castRingHom (ZMod ℓ))) = reduceModBivar ℓ data.Φ := rfl
  rw [kroneckerFibre, Polynomial.map_map, h1, ← Polynomial.map_map, h2, hKr]
  simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow]

/-- **The congruence relation on points: `T_ℓ ≡ Fr + Ver`.** At a place `A` of an algebraically closed field over `ℓ`,
with `a ∈ A`, the `ℓ + 1` roots of `Φ_ℓ(a, Y)` (the `T_ℓ`-neighbours of `j = a`) reduce to `ā^ℓ` once and to the `ℓ`-th
root `c` of `ā` `ℓ` times. In divisor terms the reduction of `T_ℓ(a)` is `Fr_*(ā) + Fr^*(ā)`, Frobenius pushforward plus
Frobenius pullback. On the proof path it is the step of Eichler–Shimura from characteristic `0` to characteristic `ℓ`
that the shtuka's Hecke ½ rests on. -/
theorem roots_kroneckerFibre_residue [IsAlgClosed K] (hKr : KroneckerCongruence ℓ data) (a : A)
    {c : ResidueField A} (hc : c ^ ℓ = residue A a) :
    (kroneckerFibre A data a).roots.map (residue A) = {residue A a ^ ℓ} + ℓ • {c} := by
  have hne : (kroneckerFibre A data a).map (residue A) ≠ 0 :=
    ((kroneckerFibre_monic A data a).map _).ne_zero
  rw [roots_map_of_map_ne_zero_of_card_eq_natDegree (residue A) hne (card_roots_kroneckerFibre A data a),
    map_residue_kroneckerFibre A data hKr a]
  have hfac : (C (residue A a ^ ℓ) - X) * (C (residue A a) - X ^ ℓ) =
      (X - C (residue A a ^ ℓ)) * (X - C c) ^ ℓ := by
    rw [sub_pow_char, ← C_pow, hc]
    ring
  rw [hfac, roots_mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow ℓ)).ne_zero, roots_X_sub_C, roots_pow,
    roots_X_sub_C]

end KroneckerRoots

end RH.MixedEichlerShimura
