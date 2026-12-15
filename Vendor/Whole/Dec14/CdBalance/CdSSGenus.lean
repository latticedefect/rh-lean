import Vendor.Whole.Dec14.CdBalance.CdShtuka
import Vendor.Dec12.SSGenus

/-!
# The Čerednik–Drinfeld shtuka on the supersingular genus

The record's supersingular genus `RH.GluedGenus.ssGenus` glues the supersingular places of the modular function field in
characteristic `q'` at level `N`. Its gluing at `q'` is Frobenius on the places by definition (`ssFrobMatrixC`), and at
`ℓ ≠ q'` it is the supersingular `ℓ`-correspondence, where `ramanujan_ssGenus` gives Ramanujan at every prime. No Brandt
matrix enters. This file puts the Čerednik–Drinfeld modification of `CdShtuka` on that genus:

* **the shtuka, Čerednik–Drinfeld form** (`AbsShtukaInfPt`): a modification balanced with `∞` as a leg, one leg, the
  moduli, class map and count of `AbsShtukaInf`, and the Frobenius equation at the leg in point form
  (`LegModuli.PointFrobeniusAt`: through points `pt`, the gluing at the leg is a map `τ` of classes and `Φ ∘ pt = pt ∘ τ`);
* **gluing at `q'` is Frobenius** (`ssGenus_nbr_self`): `nbr q' i j = [Frob i = j]` on the supersingular places;
* **Frobenius is the shift by `γ`** (`ssGenus_pointFrobeniusAt_of_cd`, `ssGenus_hecke_shift`): on the record's
  Čerednik–Drinfeld data and a global `γ` generating the prime of `R` above `q'`, the supersingular genus satisfies the
  Frobenius equation at `q'` in point form with `Φ` the geometric Frobenius of the places, and the place of `c` is glued
  to the place of `c · γ` with count `1` (`RH.CdBalance.cd_frobenius_global_of_cerednikDrinfeld`);
* **the wiring** (`cd_ss_shtuka`): the real lattices of `R` and `γR` (`exists_cdInfMod`) with the supersingular genus as
  moduli, the class map `L ↦ e[1]`, `L' ↦ e[1 · γ]`, are an `AbsShtukaInfPt` whose leg is `q'`;
* **Ramanujan on the same moduli** (`cd_ss_shtuka_ramanujan`): at level one over the residue field of a valuation ring of
  `ℚ̄` over `q'`, the moduli of that shtuka is Ramanujan at every `ℓ ≠ q'` (`ramanujan_ssGenus`).

The Čerednik–Drinfeld data and the FLT tree's statements behind `ramanujan_ssGenus` are hypotheses, as in the record.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders IsDedekindDomain NumberField ModularCurve CerednikDrinfeld
  RHIntake.FLTInputs
open scoped Quaternion Pointwise TensorProduct

namespace RH.CdBalance

section PointForm

/-- **An absolute shtuka with `∞` as a leg, Čerednik–Drinfeld form.** As `AbsShtukaInf`, with the Frobenius equation at the
leg in point form: points `pt` of the classes in a set `Q` with a map `Φ` (part of the type), through which the gluing at the
leg is a map of classes compatible with `Φ`. -/
structure AbsShtukaInfPt (ι : Type*) [Fintype ι] [DecidableEq ι] (Q : Type) (Φ : Q → Q) extends InfModification ι where
  leg : ℕ
  legs_eq : legs = {leg}
  balancedInf : toInfModification.BalancedInf
  moduli : RH.AbsoluteShtuka.LegModuli
  cls : AddSubgroup (ι → ℝ) → moduli.X
  counted : 0 < moduli.hecke leg (cls L) (cls L')
  pt : moduli.X → Q
  frobenius : moduli.PointFrobeniusAt leg Φ pt

/-- The degree of an absolute shtuka with `∞` as a leg, Čerednik–Drinfeld form, is balanced: `degChangeInf = 0`. -/
theorem AbsShtukaInfPt.degChangeInf_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Type} {Φ : Q → Q}
    (S : AbsShtukaInfPt ι Q Φ) :
    degChangeInf S.toLegModification (Fintype.card ι) S.scale = 0 :=
  (S.toInfModification.balancedInf_iff).mp S.balancedInf

end PointForm

section Genus

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
  [Fintype ↥(ssPlaces p N K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1)

open Classical in
/-- **Gluing at the characteristic is Frobenius**: in the supersingular genus, `nbr p i j = 1` when Frobenius sends the
place `i` to `j`, and `0` otherwise. -/
theorem ssGenus_nbr_self (i j : ↥(ssPlaces p N K)) :
    (RH.GluedGenus.ssGenus p K N data hKr hlegs hw).nbr p i j =
      if frobOnPlacesGeomLevel K N data hKr i.1 = j.1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  show (if hℓ : p.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨p, hℓ⟩ j i).toNat else 0) = _
  rw [dif_pos hp]
  simp only [ssHeckeFamilyC, if_pos rfl, ssFrobMatrixC, Matrix.of_apply]
  split_ifs <;> rfl

end Genus

section Wiring

variable {a b : ℚ}

/-- **The supersingular genus satisfies the Frobenius equation at `q'`, from Čerednik–Drinfeld.** If Frobenius on the
supersingular places is `e ∘ τ₀ ∘ e⁻¹` for a map `τ₀` of classes (the Čerednik–Drinfeld shift), the supersingular genus
satisfies `PointFrobeniusAt q'` with `Φ` the geometric Frobenius and `pt` the inclusion of the places. -/
theorem ssGenus_pointFrobeniusAt_of_shift {κ : Type} [Field κ] [DecidableEq κ] (q' : ℕ) [Fact q'.Prime] [CharP κ q']
    (N : ℕ) [NeZero N] [Fintype ↥(ssPlaces q' N κ)] (data : ModularPolynomialData q')
    (hKr : KroneckerCongruence q' data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC κ N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' N κ), 0 < placeWidthChar q' N x.1) {C : Type} (e : C ≃ ↥(ssPlaces q' N κ))
    (τ₀ : C → C) (hfrob : ∀ c, frobOnPlacesGeomLevel κ N data hKr (e c).1 = (e (τ₀ c)).1) :
    (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).PointFrobeniusAt q'
      (frobOnPlacesGeomLevel κ N data hKr) Subtype.val := by
  classical
  refine ⟨Subtype.val_injective, fun x => e (τ₀ (e.symm x)), fun i j => ?_, fun x => ?_⟩
  · show (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw).nbr q' i j = _
    rw [ssGenus_nbr_self q' κ N data hKr hlegs hw (i : ↥(ssPlaces q' N κ)) (j : ↥(ssPlaces q' N κ))]
    have h : frobOnPlacesGeomLevel κ N data hKr (i : ↥(ssPlaces q' N κ)).1 =
        (e (τ₀ (e.symm (i : ↥(ssPlaces q' N κ))))).1 :=
      (congrArg (fun y : ↥(ssPlaces q' N κ) => frobOnPlacesGeomLevel κ N data hKr y.1)
        (e.apply_symm_apply (i : ↥(ssPlaces q' N κ))).symm).trans (hfrob _)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext (h1.symm.trans h).symm) h2
    · exact absurd (h.trans (congrArg Subtype.val h2)) h1
    · rfl
  · show frobOnPlacesGeomLevel κ N data hKr (x : ↥(ssPlaces q' N κ)).1 =
      (e (τ₀ (e.symm (x : ↥(ssPlaces q' N κ))))).1
    exact (congrArg (fun y : ↥(ssPlaces q' N κ) => frobOnPlacesGeomLevel κ N data hKr y.1)
      (e.apply_symm_apply (x : ↥(ssPlaces q' N κ))).symm).trans (hfrob _)

/-- **The count at the leg**: the place of `c` is glued at `q'` to the place of `τ₀ c` with count `1`. -/
theorem ssGenus_hecke_shift {κ : Type} [Field κ] [DecidableEq κ] (q' : ℕ) [Fact q'.Prime] [CharP κ q']
    (N : ℕ) [NeZero N] [Fintype ↥(ssPlaces q' N κ)] (data : ModularPolynomialData q')
    (hKr : KroneckerCongruence q' data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC κ N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' N κ), 0 < placeWidthChar q' N x.1) {C : Type} (e : C ≃ ↥(ssPlaces q' N κ))
    (τ₀ : C → C) (hfrob : ∀ c, frobOnPlacesGeomLevel κ N data hKr (e c).1 = (e (τ₀ c)).1) (c : C) :
    (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).hecke q' (e c) (e (τ₀ c)) = 1 := by
  show (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw).nbr q' (e c) (e (τ₀ c)) = 1
  rw [ssGenus_nbr_self, if_pos (hfrob c)]

/-- In a Čerednik–Drinfeld modification the two lattices differ (`down = q² ≠ 1 = up`). -/
theorem IsCdInf.L_ne_L' {v : Fin 4 → ℍ[ℚ, a, b]} {γ : ℍ[ℚ, a, b]} {q : ℕ} (hq : q.Prime) {E : InfModification (Fin 4)}
    (hE : IsCdInf v γ q E) : E.L ≠ E.L' := by
  intro h
  obtain ⟨-, -, -, hd, -⟩ := hE
  have h1 : E.down = 1 := by
    rw [RH.AbsoluteShtuka.LegModification.down, ← h, inf_idem, AddSubgroup.relIndex_self]
  rw [h1] at hd
  have : q ^ 2 ≠ 1 := by
    rw [Ne, pow_eq_one_iff]
    simp [hq.ne_one]
  exact this hd.symm

/-- The Čerednik–Drinfeld modification is what `IsCdInf` says. -/
theorem isCdInf_cdInfMod (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [hp : Fact q.Prime]
    (hq : nrd γ = q) : IsCdInf v γ q (cdInfMod ha hb v hv γ hγv q hq) := by
  obtain ⟨hd, hu⟩ := cdInfMod_down_up ha hb v hv γ hγv q hq
  refine ⟨?_, ?_, rfl, hd, hu, rfl, cdInfMod_balancedInf ha hb v hv γ hγv q hq,
    cdInfMod_not_balanced ha hb v hv γ hγv q hq⟩
  · show (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup = _
    rw [range_realBasis]
  · show (Submodule.span ℤ (Set.range (realBasis ha hb _ _))).toAddSubgroup = _
    rw [range_realBasis]

open Classical in
/-- The class map of the Čerednik–Drinfeld shtuka: `L'` goes to `x'`, every other lattice to `x`. -/
def cdCls {X : Type} (L' : AddSubgroup (Fin 4 → ℝ)) (x x' : X) : AddSubgroup (Fin 4 → ℝ) → X :=
  fun M => if M = L' then x' else x

theorem cdCls_self {X : Type} (L' : AddSubgroup (Fin 4 → ℝ)) (x x' : X) : cdCls L' x x' L' = x' := by
  simp [cdCls]

theorem cdCls_of_ne {X : Type} {L L' : AddSubgroup (Fin 4 → ℝ)} (h : L ≠ L') (x x' : X) : cdCls L' x x' L = x := by
  simp [cdCls, h]

/-- **The Čerednik–Drinfeld shtuka on the supersingular genus.** The modification of `cdInfMod` (the real lattices of an
order `O = span ℤ v` and of `γO`, scale `1/q'`), the supersingular genus in characteristic `q'` at level `N` as moduli,
the class map sending `L` to the place `e c₀` and `L'` to `e (τ₀ c₀)`, and the Frobenius equation at `q'` in point form
with `Φ` the geometric Frobenius of the places, given that Frobenius is `e ∘ τ₀ ∘ e⁻¹` (`hfrob`). -/
def cdSSShtuka (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q' : ℕ) [Fact q'.Prime]
    (hq : nrd γ = q') {κ : Type} [Field κ] [DecidableEq κ] [CharP κ q'] (N : ℕ) [NeZero N]
    [Fintype ↥(ssPlaces q' N κ)] (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC κ N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' N κ), 0 < placeWidthChar q' N x.1) {C : Type} (e : C ≃ ↥(ssPlaces q' N κ))
    (c₀ : C) (τ₀ : C → C) (hfrob : ∀ c, frobOnPlacesGeomLevel κ N data hKr (e c).1 = (e (τ₀ c)).1) :
    AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place κ (modularFunctionFieldC κ N)) (frobOnPlacesGeomLevel κ N data hKr) where
  toInfModification := cdInfMod ha hb v hv γ hγv q' hq
  leg := q'
  legs_eq := rfl
  balancedInf := cdInfMod_balancedInf ha hb v hv γ hγv q' hq
  moduli := RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)
  cls := cdCls (cdInfMod ha hb v hv γ hγv q' hq).L' (e c₀) (e (τ₀ c₀))
  counted := by
    have hne := (isCdInf_cdInfMod ha hb v hv γ hγv q' hq).L_ne_L' (Fact.out : q'.Prime)
    have h := ssGenus_hecke_shift q' N data hKr hlegs hw e τ₀ hfrob c₀
    have hpos : 0 < (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).hecke q'
        (e c₀) (e (τ₀ c₀)) := by rw [h]; exact one_pos
    have hc := congrArg₂
      (fun x y : (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).X =>
        (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).hecke q' x y)
      (cdCls_of_ne (X := (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).X) hne
        (e c₀) (e (τ₀ c₀)))
      (cdCls_self (X := (RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw)).X)
        (cdInfMod ha hb v hv γ hγv q' hq).L' (e c₀) (e (τ₀ c₀)))
    exact hc ▸ hpos
  pt := Subtype.val
  frobenius := ssGenus_pointFrobeniusAt_of_shift q' N data hKr hlegs hw e τ₀ hfrob

open Classical in
/-- **The wiring.** On the record's Čerednik–Drinfeld data at `q'` and level `N` (as in
`cd_frobenius_global_of_cerednikDrinfeld`), with the Eichler order `R = span ℤ v` and a global `γ` of reduced norm `q'`
generating its prime above `q'`: the real lattices of `R` and `γR` at scale `1/q'`, with the supersingular genus as
moduli and the geometric Frobenius of the places, form an absolute shtuka with `∞` as a leg in Čerednik–Drinfeld form,
with leg `q'`. -/
theorem cd_ss_shtuka
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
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
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data) [Fintype ↥(ssPlaces q' N κ)]
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC κ N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' N κ), 0 < placeWidthChar q' N x.1)
    (v : Fin 4 → ℍ[ℚ, a, b]) (hRv : Submodule.span ℤ (Set.range v) = R)
    (γ : (ℍ[ℚ, a, b])ˣ) (hq : nrd (γ : ℍ[ℚ, a, b]) = q')
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • R ↔ h ∈ R ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h))) :
    ∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place κ (modularFunctionFieldC κ N)) (frobOnPlacesGeomLevel κ N data hKr),
      IsCdInf v (γ : ℍ[ℚ, a, b]) q' S.toInfModification ∧ S.leg = q' ∧
        S.moduli = RH.AbsoluteShtuka.ofGenus (RH.GluedGenus.ssGenus q' κ N data hKr hlegs hw) := by
  have hRo : IsOrder R := hR ▸ hΛ₁.isOrder.inf hm.isOrder
  have hO : IsOrder (Submodule.span ℤ (Set.range v)) := hRv ▸ hRo
  have hv := det_coordMatrix_ne_zero_of_isOrder v hO
  have hγv : ∀ i, (γ : ℍ[ℚ, a, b]) * v i ∈ Submodule.span ℤ (Set.range v) := fun i => by
    rw [hRv]
    exact ((hγ _).mp (Submodule.smul_mem_pointwise_smul (v i) γ _
      (hRv ▸ Submodule.subset_span ⟨i, rfl⟩))).1
  obtain ⟨-, -, hfrob⟩ := cd_frobenius_global_of_cerednikDrinfeld q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m
    hm₁ hmN hm R hR hRN e he data hKr γ hγ
  exact ⟨cdSSShtuka hdef.1 hdef.2.1 v hv (γ : ℍ[ℚ, a, b]) hγv q' hq N data hKr hlegs hw e
    (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1) _ hfrob,
    isCdInf_cdInfMod hdef.1 hdef.2.1 v hv _ hγv q' hq, rfl, rfl⟩

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **Ramanujan on the moduli of the Čerednik–Drinfeld shtuka.** At level one, over the residue field `κ` of a valuation
ring `A` of `ℚ̄` over `q'`: on the record's Čerednik–Drinfeld data and the FLT tree's statements behind
`ramanujan_ssGenus`, the Čerednik–Drinfeld shtuka of `cd_ss_shtuka` exists with the supersingular genus as moduli, and
that genus's gluing at every prime `ℓ ≠ q'` is a half-step family satisfying Ramanujan. -/
theorem cd_ss_shtuka_ramanujan
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (q' : ℕ) [Fact q'.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q')
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) q'] [Algebra (ZMod q') (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField A)]
    (X₁ : WeierstrassCurve (IsLocalRing.ResidueField A)) [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((1 : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = 1)
    [Fintype ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A))]
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A)))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
        (W : WeierstrassCurve (IsLocalRing.ResidueField A)) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point),
        χ ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet (IsLocalRing.ResidueField A) X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve (IsLocalRing.ResidueField A)) [W'.IsElliptic]
          (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point),
          ψ' ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) W' W →
          ψ'.comp ψ = (1 : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (1 : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet (IsLocalRing.ResidueField A) X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = 1 →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace (IsLocalRing.ResidueField A) 1 W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full (IsLocalRing.ResidueField A) 1)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar q' 1 x.1)
    (v : Fin 4 → ℍ[ℚ, a, b]) (hRv : Submodule.span ℤ (Set.range v) = R)
    (γ : (ℍ[ℚ, a, b])ˣ) (hq : nrd (γ : ℍ[ℚ, a, b]) = q')
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • R ↔ h ∈ R ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h))) :
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
        (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
        (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
      IsCdInf v (γ : ℍ[ℚ, a, b]) q' S.toInfModification ∧ S.leg = q' ∧
        S.moduli = RH.AbsoluteShtuka.ofGenus
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
    ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ q' →
      ∃ F : YangMills.HalfStepFamily
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
        F.q = ℓ ∧ (∀ i j, F.count i j =
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  have hq'1 : ¬ q' ∣ 1 := (Fact.out : q'.Prime).not_dvd_one
  refine ⟨cd_ss_shtuka q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ 1 hq'1 m hm₁ hmN hm R hR hRN e he data hKr hlegs hw
    v hRv γ hq hγ, fun ℓ hℓ => ?_⟩
  have : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  obtain ⟨F, hFq, hFc, -, hFR⟩ := RH.GluedGenus.ramanujan_ssGenus_vendored hToric hComm hES hSMul hWeil hRedSmul
    hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD q' A hA data hKr hlegs hw ℓ hℓ
  exact ⟨F, hFq, hFc, hFR⟩

/-- The conjugate of a lattice by the idele `1` is the lattice. -/
theorem conjByFiniteIdele_one (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set ℍ[ℚ, a, b]) = ⊤) : Submodule.conjByFiniteIdele Λ 1 = Λ := by
  conv_rhs => rw [← Submodule.ofFiniteIdele_one Λ hfg hspan]
  have h1 : (AddMonoidHom.mulRight (((1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)⁻¹ :
      (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)).comp
      (AddMonoidHom.mulLeft ((1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
        ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) =
      AddMonoidHom.mulLeft ((1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
        ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) := by
    ext x
    simp
  ext z
  rw [Submodule.mem_conjByFiniteIdele_iff, Submodule.mem_ofFiniteIdele_iff, h1]

/-- The idele `1` lies in the adelic box of an order. -/
theorem one_mem_finiteAdeleBox {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) :
    ((1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) ∈
      Submodule.finiteAdeleBox Λ := by
  rw [Units.val_one, Algebra.TensorProduct.one_def]
  exact AddSubgroup.subset_closure ⟨1, hΛ.one_mem, 1, fun v => one_mem _, rfl⟩

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **Level one, for a maximal order.** `cd_ss_shtuka_ramanujan` with `m = 1` and `R = Λ₁`: the Eichler-order data
discharged. On the Čerednik–Drinfeld data for the maximal order `Λ₁ = span ℤ v` (Deuring's curve `X₁` with `θ₁`, the
matching `e` with `he`) and the FLT tree's statements, the Čerednik–Drinfeld shtuka with the supersingular genus as
moduli exists, and its moduli is Ramanujan at every `ℓ ≠ q'`. -/
theorem cd_ss_shtuka_ramanujan_maximal
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (q' : ℕ) [Fact q'.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q')
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) q'] [Algebra (ZMod q') (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField A)]
    (X₁ : WeierstrassCurve (IsLocalRing.ResidueField A)) [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    [Fintype ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A))]
    (e : ClassSet (Submodule.finiteIdeleStabilizer Λ₁) ≃ ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A)))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
        (W : WeierstrassCurve (IsLocalRing.ResidueField A)) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point),
        χ ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet (IsLocalRing.ResidueField A) X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve (IsLocalRing.ResidueField A)) [W'.IsElliptic]
          (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point),
          ψ' ∈ WeierstrassCurve.rationalHomSet (IsLocalRing.ResidueField A) W' W →
          ψ'.comp ψ = (1 : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (1 : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet (IsLocalRing.ResidueField A) X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = 1 →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer Λ₁) x)).1.toValuationSubring =
          (moduliPlace (IsLocalRing.ResidueField A) 1 W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full (IsLocalRing.ResidueField A) 1)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar q' 1 x.1)
    (v : Fin 4 → ℍ[ℚ, a, b]) (hRv : Submodule.span ℤ (Set.range v) = Λ₁)
    (γ : (ℍ[ℚ, a, b])ˣ) (hq : nrd (γ : ℍ[ℚ, a, b]) = q')
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • Λ₁ ↔ h ∈ Λ₁ ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h))) :
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
        (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
        (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
      IsCdInf v (γ : ℍ[ℚ, a, b]) q' S.toInfModification ∧ S.leg = q' ∧
        S.moduli = RH.AbsoluteShtuka.ofGenus
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
    ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ q' →
      ∃ F : YangMills.HalfStepFamily
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
        F.q = ℓ ∧ (∀ i j, F.count i j =
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  have hΛo := hΛ₁.isOrder
  have hconj := conjByFiniteIdele_one Λ₁ hΛo.fg hΛo.spanTop
  have hbox := one_mem_finiteAdeleBox hΛo
  refine cd_ss_shtuka_ramanujan hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ
    hCorr hWcomm hWexch hWpos hPD q' A hA X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ 1 hbox ?_ (by rw [hconj]; exact hΛ₁) Λ₁
    (by rw [hconj, inf_idem]) (AddSubgroup.relIndex_self _) e (by simpa only [mul_one] using he) data hKr hlegs hw
    v hRv γ hq hγ
  simpa using hbox

end Wiring

end RH.CdBalance
