import Vendor.Whole.Dec14.CdBalance.CdCovolume
import Vendor.Whole.Dec14.CdBalance.CdGammaThirteen

/-!
# An absolute shtuka with `∞` as a leg

`RH.AbsoluteShtuka.AbsShtuka` asks for balance at the finite primes (`[L : L ⊓ L'] = [L' : L ⊓ L']`), which the
Čerednik–Drinfeld shift `R ↦ γR` misses by `2 log q`. Here `∞` is a leg and balance is read off the covolume:

* **scaling any lattice** (`scaleLattice`, `covolume_scaleLattice`): for a lattice `L` of `ℝ^ι`, `s·L` (the pullback by
  `x ↦ s⁻¹x`) has covolume `|s|ⁿ covol L`;
* **the modification** (`InfModification`): two lattices `L`, `L'` of `ℝ^ι` (discrete, spanning), legs at the primes of
  the indices `[L : L ⊓ L']`, `[L' : L ⊓ L']`, and a scale `c > 0` of the form at `∞` on `L'`;
* **the `∞` leg from covolumes** (`span_inf_eq_top`, `InfModification.degChangeInf_eq_covolume`): `L ⊓ L'` is a lattice
  (finite index), and `covol (L ⊓ L') = [L : L ⊓ L'] covol L = [L' : L ⊓ L'] covol L'`, so `degChangeInf` is
  `log covol L − log covol (√c·L')`;
* **balanced with `∞` as a leg** (`InfModification.BalancedInf`, `balancedInf_iff`): `covol L = covol (√c·L')`, equivalent
  to `degChangeInf = 0`;
* **the shtuka** (`AbsShtukaInf`): such a modification with one leg, balanced at `∞`, with the moduli, class map, count and
  Frobenius equation of `RH.AbsoluteShtuka.AbsShtuka` (`AbsShtukaInf.ofInf`);
* **E8, with no hypothesis** (`e8InfMod`, `e8ShtukaInf`): Kneser's step of E8 at every prime `p`, read in `ℝ⁸`
  (`LegModification.mapInj`, `realLat`), at scale `1`, with the genus of rank 8 and `globalHolonomy_rank8`;
* **Čerednik–Drinfeld** (`cdInfMod`, `exists_cdInfMod`): for a definite `ℍ[ℚ, a, b]`, an order `O = span ℤ v` and a `γ`
  with `nrd γ = q` prime and `γO ⊆ O`, the real lattices of `O` and `γO` with scale `q⁻¹` form a modification with
  `legs = {q}`, `down = q²` (covolume ratio), `up = 1`, balanced with `∞` as a leg and not at the finite legs; at the
  class-number-one primes (`cd_inf_two` … `cd_inf_thirteen`) from `gamma_two` … `gamma_thirteen`.

What is not built: the moduli and Frobenius equation of the quaternion class set (inputs of `AbsShtukaInf.ofInf` for the
Čerednik–Drinfeld modification), and the tie of the lattices to `GluedGenus`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders
open scoped Quaternion Pointwise

namespace RH.CdBalance

section Lattices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `x ↦ s • x` on `ℝ^ι`, a continuous linear equivalence for `s ≠ 0`. -/
def scaleEquiv (s : ℝ) (hs : s ≠ 0) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  (LinearEquiv.smulOfUnit (Units.mk0 s hs)).toContinuousLinearEquiv

omit [DecidableEq ι] in
theorem scaleEquiv_apply (s : ℝ) (hs : s ≠ 0) (x : ι → ℝ) : scaleEquiv s hs x = s • x := rfl

omit [DecidableEq ι] in
theorem scaleEquiv_symm_apply (s : ℝ) (hs : s ≠ 0) (x : ι → ℝ) : (scaleEquiv s hs).symm x = s⁻¹ • x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, scaleEquiv_apply, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- **`s·L`**: the lattice `L` with lengths scaled by `s` (the form scaled by `s²`), as the pullback of `L` by
`x ↦ s⁻¹x`. -/
abbrev scaleLattice (L : Submodule ℤ (ι → ℝ)) (s : ℝ) (hs : s ≠ 0) : Submodule ℤ (ι → ℝ) :=
  ZLattice.comap ℝ L (scaleEquiv (ι := ι) s⁻¹ (inv_ne_zero hs)).toLinearMap

/-- **Scaling multiplies covolume by `|s|ⁿ`**, for any lattice of `ℝ^ι`. -/
theorem covolume_scaleLattice (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ)
    (hs : s ≠ 0) :
    ZLattice.covolume (scaleLattice L s hs) = |s| ^ Fintype.card ι * ZLattice.covolume L := by
  let b := IsZLattice.basis L
  let e := (scaleEquiv (ι := ι) s⁻¹ (inv_ne_zero hs)).toLinearEquiv
  rw [ZLattice.covolume_eq_det L b, ZLattice.covolume_eq_det _ (b.ofZLatticeComap ℝ L e)]
  have h : Matrix.of (Subtype.val ∘ ⇑(b.ofZLatticeComap ℝ L e)) = s • Matrix.of (Subtype.val ∘ ⇑b) := by
    ext i j
    have e1 : e.symm (b i).1 = s • (b i).1 := by
      show (scaleEquiv (ι := ι) s⁻¹ (inv_ne_zero hs)).toLinearEquiv.symm _ = _
      rw [ContinuousLinearEquiv.coe_symm_toLinearEquiv, scaleEquiv_symm_apply, inv_inv]
    simp [Module.Basis.ofZLatticeComap_apply, e1]
  rw [h, Matrix.det_smul, abs_mul, abs_pow]

omit [Fintype ι] [DecidableEq ι] in
/-- **A sublattice of finite index still spans**: if `L` spans and `[L : L ⊓ L']` is finite, `L ⊓ L'` spans. -/
theorem span_inf_eq_top (L L' : Submodule ℤ (ι → ℝ)) (hL : Submodule.span ℝ (L : Set (ι → ℝ)) = ⊤)
    (h : (L.toAddSubgroup ⊓ L'.toAddSubgroup).relIndex L.toAddSubgroup ≠ 0) :
    Submodule.span ℝ ((L ⊓ L' : Submodule ℤ (ι → ℝ)) : Set (ι → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← hL, Submodule.span_le]
  intro x hx
  obtain ⟨n, hn, -, hmem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero h hx
  have hm : n • x ∈ (L ⊓ L' : Submodule ℤ (ι → ℝ)) :=
    Submodule.mem_inf.mpr ⟨(AddSubgroup.mem_inf.mp (AddSubgroup.mem_inf.mp hmem).1).1,
      (AddSubgroup.mem_inf.mp (AddSubgroup.mem_inf.mp hmem).1).2⟩
  have hx' : x = (n : ℝ)⁻¹ • (n • x) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  rw [SetLike.mem_coe, hx']
  exact Submodule.smul_mem _ _ (Submodule.subset_span hm)

end Lattices

section InfShtuka

/-- **A modification with `∞` as a leg.** Two lattices `L`, `L'` of `ℝ^ι` (discrete and spanning, Mathlib's
`IsZLattice`), the finite legs of `LegModification`, and a scale `c > 0` of the form at `∞` on `L'`. -/
structure InfModification (ι : Type*) [Fintype ι] [DecidableEq ι] extends
    RH.AbsoluteShtuka.LegModification (ι → ℝ) where
  Lz : Submodule ℤ (ι → ℝ)
  L'z : Submodule ℤ (ι → ℝ)
  [discL : DiscreteTopology Lz]
  [zlatL : IsZLattice ℝ Lz]
  [discL' : DiscreteTopology L'z]
  [zlatL' : IsZLattice ℝ L'z]
  L_eq : L = Lz.toAddSubgroup
  L'_eq : L' = L'z.toAddSubgroup
  scale : ℝ
  scale_pos : 0 < scale

attribute [instance] InfModification.discL InfModification.zlatL InfModification.discL' InfModification.zlatL'

namespace InfModification

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : InfModification ι)

/-- **`degChangeInf` is the drop in log covolume**: `log covol L − log covol (√c·L')`. The finite part comes from
`covol (L ⊓ L') = [L : L ⊓ L'] covol L = [L' : L ⊓ L'] covol L'`, the `∞` part from `covolume_scaleLattice`. -/
theorem degChangeInf_eq_covolume :
    degChangeInf E.toLegModification (Fintype.card ι) E.scale =
      Real.log (ZLattice.covolume E.Lz) -
        Real.log (ZLattice.covolume (scaleLattice E.L'z (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne')) := by
  have hdown : (E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.Lz.toAddSubgroup = E.down := by
    rw [RH.AbsoluteShtuka.LegModification.down, E.L_eq, E.L'_eq]
  have hup : (E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.L'z.toAddSubgroup = E.up := by
    rw [RH.AbsoluteShtuka.LegModification.up, E.L_eq, E.L'_eq]
  have hd0 : E.down ≠ 0 := E.down_ne_zero
  have hu0 : E.up ≠ 0 := E.up_ne_zero
  have : DiscreteTopology ↥(E.Lz ⊓ E.L'z) :=
    DiscreteTopology.of_subset (inferInstance : DiscreteTopology E.Lz) (fun _ hx => (Submodule.mem_inf.mp hx).1)
  have : IsZLattice ℝ (E.Lz ⊓ E.L'z) :=
    ⟨span_inf_eq_top E.Lz E.L'z IsZLattice.span_top (by rw [hdown]; exact hd0)⟩
  have h1 : ZLattice.covolume (E.Lz ⊓ E.L'z) / ZLattice.covolume E.Lz =
      ((E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.Lz.toAddSubgroup : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex (E.Lz ⊓ E.L'z) E.Lz inf_le_left
  have h2 : ZLattice.covolume (E.Lz ⊓ E.L'z) / ZLattice.covolume E.L'z =
      ((E.Lz.toAddSubgroup ⊓ E.L'z.toAddSubgroup).relIndex E.L'z.toAddSubgroup : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex (E.Lz ⊓ E.L'z) E.L'z inf_le_right
  rw [hdown] at h1
  rw [hup] at h2
  have hA := ZLattice.covolume_pos E.Lz
  have hB := ZLattice.covolume_pos E.L'z
  have hC := ZLattice.covolume_pos (E.Lz ⊓ E.L'z)
  have e1 : Real.log (ZLattice.covolume (E.Lz ⊓ E.L'z)) - Real.log (ZLattice.covolume E.Lz) = Real.log E.down := by
    rw [← Real.log_div hC.ne' hA.ne', h1]
  have e2 : Real.log (ZLattice.covolume (E.Lz ⊓ E.L'z)) - Real.log (ZLattice.covolume E.L'z) = Real.log E.up := by
    rw [← Real.log_div hC.ne' hB.ne', h2]
  have hs : 0 < Real.sqrt E.scale := Real.sqrt_pos.mpr E.scale_pos
  rw [covolume_scaleLattice, abs_of_pos hs, Real.log_mul (pow_ne_zero _ hs.ne') hB.ne', Real.log_pow,
    Real.log_sqrt E.scale_pos.le, degChangeInf, RH.AbsoluteShtuka.LegModification.degChange]
  linear_combination e1 - e2

/-- **Balanced with `∞` as a leg**: `L` and `√c·L'` have the same covolume. -/
def BalancedInf : Prop :=
  ZLattice.covolume E.Lz =
    ZLattice.covolume (scaleLattice E.L'z (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne')

/-- **Covolume balance is `degChangeInf = 0`.** -/
theorem balancedInf_iff : E.BalancedInf ↔ degChangeInf E.toLegModification (Fintype.card ι) E.scale = 0 := by
  rw [E.degChangeInf_eq_covolume, sub_eq_zero]
  constructor
  · intro h
    rw [BalancedInf] at h
    rw [h]
  · intro h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (ZLattice.covolume_pos E.Lz))
      (Set.mem_Ioi.mpr (ZLattice.covolume_pos
        (scaleLattice E.L'z (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne'))) h

end InfModification

/-- **An absolute shtuka with `∞` as a leg.** A modification of lattices of `ℝ^ι` with one finite leg, balanced with `∞`
as a leg, with the moduli, class map, count and Frobenius equation of `RH.AbsoluteShtuka.AbsShtuka`. -/
structure AbsShtukaInf (ι : Type*) [Fintype ι] [DecidableEq ι] extends InfModification ι where
  leg : ℕ
  legs_eq : legs = {leg}
  balancedInf : toInfModification.BalancedInf
  moduli : RH.AbsoluteShtuka.LegModuli
  cls : AddSubgroup (ι → ℝ) → moduli.X
  counted : 0 < moduli.hecke leg (cls L) (cls L')
  frobenius : moduli.FrobeniusEquation

/-- **The degree of an absolute shtuka with `∞` as a leg is balanced**: `degChangeInf = 0`. -/
theorem AbsShtukaInf.degChangeInf_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : AbsShtukaInf ι) :
    degChangeInf S.toLegModification (Fintype.card ι) S.scale = 0 :=
  (S.toInfModification.balancedInf_iff).mp S.balancedInf

/-- An absolute shtuka with `∞` as a leg from a one-leg modification balanced at `∞` and the moduli data. -/
def AbsShtukaInf.ofInf {ι : Type*} [Fintype ι] [DecidableEq ι] (E : InfModification ι) (leg : ℕ)
    (hlegs : E.legs = {leg}) (hbal : E.BalancedInf) (M : RH.AbsoluteShtuka.LegModuli)
    (cls : AddSubgroup (ι → ℝ) → M.X) (hcount : 0 < M.hecke leg (cls E.L) (cls E.L'))
    (hfrob : M.FrobeniusEquation) : AbsShtukaInf ι where
  toInfModification := E
  leg := leg
  legs_eq := hlegs
  balancedInf := hbal
  moduli := M
  cls := cls
  counted := hcount
  frobenius := hfrob

end InfShtuka

section CD

variable {a b : ℚ}

/-- `realEmb` as an additive map. -/
def realEmbHom : ℍ[ℚ, a, b] →+ (Fin 4 → ℝ) where
  toFun := realEmb
  map_zero' := by
    funext j
    simp [realEmb]
  map_add' x y := by
    funext j
    simp [realEmb, mul_add]

theorem realEmb_mem_span (v : Fin 4 → ℍ[ℚ, a, b]) {x : ℍ[ℚ, a, b]} (hx : x ∈ Submodule.span ℤ (Set.range v)) :
    realEmb x ∈ Submodule.span ℤ (Set.range fun i => realEmb (v i)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show realEmb (0 : ℍ[ℚ, a, b]) = 0 from map_zero realEmbHom]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [show realEmb (y + z) = realEmb y + realEmb z from map_add realEmbHom y z]
    exact add_mem hy hz
  | smul n y _ hy =>
    rw [show realEmb (n • y) = n • realEmb y from map_zsmul realEmbHom n y]
    exact Submodule.smul_mem _ n hy

theorem realBasis_apply (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (i : Fin 4) : realBasis ha hb v hv i = realEmb (v i) :=
  basisOfDet_apply _ _ i

theorem range_realBasis (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) :
    Set.range (realBasis ha hb v hv) = Set.range fun i => realEmb (v i) := by
  congr 1
  funext i
  exact realBasis_apply ha hb v hv i

/-- **The left shift in coordinates**: `C(γv) = C(v)·Mᵀ`, `M` the matrix of `x ↦ γx`. -/
theorem coordMatrix_mulLeft (v : Fin 4 → ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) :
    coordMatrix (fun i => γ * v i) =
      coordMatrix v * (LinearMap.toMatrix (basisOneIJK a 0 b) (basisOneIJK a 0 b)
        (LinearMap.mulLeft ℚ γ)).transpose := by
  ext i j
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (basisOneIJK a 0 b) (basisOneIJK a 0 b)
    (LinearMap.mulLeft ℚ γ) (v i)) j
  rw [LinearMap.mulLeft_apply] at h
  simp only [coordMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← h]
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem det_coordMatrix_mulLeft (v : Fin 4 → ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) :
    (coordMatrix fun i => γ * v i).det = (coordMatrix v).det * nrd γ ^ 2 := by
  rw [coordMatrix_mulLeft, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, det_mulLeft]

theorem det_coordMatrix_mulLeft_ne_zero (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : nrd γ ≠ 0) : (coordMatrix fun i => γ * v i).det ≠ 0 := by
  rw [det_coordMatrix_mulLeft]
  exact mul_ne_zero hv (pow_ne_zero 2 hγ)

/-- The generators of an order have nonzero coordinate determinant (they span `ℍ[ℚ, a, b]` over `ℚ`). -/
theorem det_coordMatrix_ne_zero_of_isOrder (v : Fin 4 → ℍ[ℚ, a, b])
    (hO : IsOrder (Submodule.span ℤ (Set.range v))) : (coordMatrix v).det ≠ 0 := by
  have hsp : Submodule.span ℚ (Set.range v) = ⊤ := by
    have h := hO.spanTop
    rwa [Submodule.span_span_of_tower] at h
  have hcard : Fintype.card (Fin 4) = Module.finrank ℚ ℍ[ℚ, a, b] := by
    rw [QuaternionAlgebra.finrank_eq_four, Fintype.card_fin]
  have hli : LinearIndependent ℚ v := linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hcard
  have hb : ⇑(basisOfLinearIndependentOfCardEqFinrank hli hcard) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  rw [← hb]
  exact det_coordMatrix_ne_zero _

/-- **The left shift multiplies covolume by `nrd(γ)²`.** -/
theorem covolume_realBasis_mulLeft (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b])
    (hv : (coordMatrix v).det ≠ 0) (hvγ : (coordMatrix fun i => γ * v i).det ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v i) hvγ))) =
      ((nrd γ : ℚ) : ℝ) ^ 2 * ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb v hv))) := by
  rw [covolume_realBasis, covolume_realBasis, det_coordMatrix_mulLeft, Rat.cast_mul, Rat.cast_pow, abs_mul,
    abs_of_nonneg (sq_nonneg ((nrd γ : ℚ) : ℝ))]
  ring

/-- `γO ⊆ O` on the real lattices. -/
theorem cd_le (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hvγ : (coordMatrix fun i => γ * v i).det ≠ 0)
    (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) :
    Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v i) hvγ)) ≤
      Submodule.span ℤ (Set.range (realBasis ha hb v hv)) := by
  rw [Submodule.span_le, range_realBasis, range_realBasis]
  rintro _ ⟨i, rfl⟩
  exact realEmb_mem_span v (hγv i)

/-- **The index from covolumes**: `[O : γO] = q²` on the real lattices, as the covolume ratio. -/
theorem cd_relIndex (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hvγ : (coordMatrix fun i => γ * v i).det ≠ 0)
    (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) (hq : nrd γ = q) :
    (Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v i) hvγ))).toAddSubgroup.relIndex
      (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup = q ^ 2 := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex _ _ (cd_le ha hb v hv γ hvγ hγv)
  have hA : 0 < ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb v hv))) :=
    ZLattice.covolume_pos (Submodule.span ℤ (Set.range (realBasis ha hb v hv)))
  rw [covolume_realBasis_mulLeft ha hb v γ hv hvγ, hq, mul_div_assoc, div_self hA.ne', mul_one] at h
  exact_mod_cast h.symm

/-- **The Čerednik–Drinfeld modification with `∞` as a leg.** For a definite `ℍ[ℚ, a, b]`, generators `v` of an order
`O`, and `γ` with `nrd γ = q` prime and `γO ⊆ O`: `L` the real lattice of `O`, `L'` that of `γO`, `legs = {q}`, scale
`q⁻¹`. -/
def cdInfMod (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [hp : Fact q.Prime]
    (hq : nrd γ = q) : InfModification (Fin 4) where
  L := (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup
  L' := (Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v i)
    (det_coordMatrix_mulLeft_ne_zero v hv γ (by rw [hq]; exact_mod_cast hp.out.ne_zero))))).toAddSubgroup
  legs := {q}
  legs_prime p hp' := by
    rw [Finset.mem_singleton] at hp'
    rw [hp']
    exact hp.out
  down_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (cd_le ha hb v hv γ _ hγv)),
      cd_relIndex ha hb v hv γ _ hγv q hq]
    exact pow_ne_zero 2 hp.out.ne_zero
  up_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (cd_le ha hb v hv γ _ hγv)), AddSubgroup.relIndex_self]
    exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (cd_le ha hb v hv γ _ hγv)),
      cd_relIndex ha hb v hv γ _ hγv q hq, Nat.primeFactors_pow _ two_ne_zero, hp.out.primeFactors]
  up_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (cd_le ha hb v hv γ _ hγv)), AddSubgroup.relIndex_self]
    simp
  Lz := Submodule.span ℤ (Set.range (realBasis ha hb v hv))
  L'z := Submodule.span ℤ (Set.range (realBasis ha hb (fun i => γ * v i)
    (det_coordMatrix_mulLeft_ne_zero v hv γ (by rw [hq]; exact_mod_cast hp.out.ne_zero))))
  L_eq := rfl
  L'_eq := rfl
  scale := (q : ℝ)⁻¹
  scale_pos := inv_pos.mpr (by exact_mod_cast hp.out.pos)

/-- **`down = q²`, `up = 1`**: the index is the covolume ratio. -/
theorem cdInfMod_down_up (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [hp : Fact q.Prime]
    (hq : nrd γ = q) :
    (cdInfMod ha hb v hv γ hγv q hq).down = q ^ 2 ∧ (cdInfMod ha hb v hv γ hγv q hq).up = 1 := by
  constructor
  · dsimp only [RH.AbsoluteShtuka.LegModification.down, RH.AbsoluteShtuka.LegModification.up, cdInfMod]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (cd_le ha hb v hv γ _ hγv)),
      cd_relIndex ha hb v hv γ _ hγv q hq]
  · dsimp only [RH.AbsoluteShtuka.LegModification.down, RH.AbsoluteShtuka.LegModification.up, cdInfMod]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (cd_le ha hb v hv γ _ hγv)), AddSubgroup.relIndex_self]

/-- **Balanced with `∞` as a leg**: at scale `q⁻¹` the real lattices of `O` and `γO` have the same covolume. -/
theorem cdInfMod_balancedInf (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [hp : Fact q.Prime]
    (hq : nrd γ = q) : (cdInfMod ha hb v hv γ hγv q hq).BalancedInf := by
  dsimp only [InfModification.BalancedInf, cdInfMod]
  rw [covolume_scaleLattice, covolume_realBasis_mulLeft ha hb v γ hv, hq]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hp.out.pos
  have h4 : |Real.sqrt ((q : ℝ)⁻¹)| ^ Fintype.card (Fin 4) = ((q : ℝ) ^ 2)⁻¹ := by
    rw [abs_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hqpos)), Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, Real.sq_sqrt (inv_pos.mpr hqpos).le, inv_pow]
  rw [h4]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hqpos.ne'), one_mul]

/-- **Not balanced at the finite legs**: `down = q² ≠ 1 = up`. -/
theorem cdInfMod_not_balanced (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγv : ∀ i, γ * v i ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [hp : Fact q.Prime]
    (hq : nrd γ = q) : ¬ (cdInfMod ha hb v hv γ hγv q hq).Balanced := by
  rw [RH.AbsoluteShtuka.LegModification.balanced_iff]
  obtain ⟨hd, hu⟩ := cdInfMod_down_up ha hb v hv γ hγv q hq
  rw [hd, hu, pow_eq_one_iff]
  simp [hp.out.ne_one]

/-- **The Čerednik–Drinfeld modification at `q`** for generators `v` and `γ`: `L` and `L'` are the real lattices of `O`
and `γO`, one leg `q`, `down = q²`, `up = 1`, scale `q⁻¹`, balanced with `∞` as a leg and not at the finite legs. -/
def IsCdInf (v : Fin 4 → ℍ[ℚ, a, b]) (γ : ℍ[ℚ, a, b]) (q : ℕ) (E : InfModification (Fin 4)) : Prop :=
  E.L = (Submodule.span ℤ (Set.range fun i => realEmb (v i))).toAddSubgroup ∧
    E.L' = (Submodule.span ℤ (Set.range fun i => realEmb (γ * v i))).toAddSubgroup ∧
    E.legs = {q} ∧ E.down = q ^ 2 ∧ E.up = 1 ∧ E.scale = (q : ℝ)⁻¹ ∧ E.BalancedInf ∧ ¬ E.Balanced

/-- **From an order and its `γ`.** For a definite `ℍ[ℚ, a, b]`, an order `O = span ℤ v` and a unit `γ` with
`nrd γ = q` prime and `γO = {h ∈ O | h = 0 ∨ q ∣ nrd h}` (the form `gamma_two` … `gamma_thirteen` give), the
Čerednik–Drinfeld modification with `∞` as a leg exists. -/
theorem exists_cdInfMod (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b])
    (hO : IsOrder (Submodule.span ℤ (Set.range v))) (q : ℕ) [hp : Fact q.Prime] (γ : (ℍ[ℚ, a, b])ˣ)
    (hq : nrd (γ : ℍ[ℚ, a, b]) = q)
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • Submodule.span ℤ (Set.range v) ↔
      h ∈ Submodule.span ℤ (Set.range v) ∧ (h = 0 ∨ 1 ≤ padicValRat q (nrd h))) :
    ∃ E : InfModification (Fin 4), IsCdInf v (γ : ℍ[ℚ, a, b]) q E := by
  have hv := det_coordMatrix_ne_zero_of_isOrder v hO
  have hγv : ∀ i, (γ : ℍ[ℚ, a, b]) * v i ∈ Submodule.span ℤ (Set.range v) := fun i =>
    ((hγ _).mp (Submodule.smul_mem_pointwise_smul (v i) γ _ (Submodule.subset_span ⟨i, rfl⟩))).1
  obtain ⟨hd, hu⟩ := cdInfMod_down_up ha hb v hv γ hγv q hq
  refine ⟨cdInfMod ha hb v hv γ hγv q hq, ?_, ?_, rfl, hd, hu, rfl, cdInfMod_balancedInf ha hb v hv γ hγv q hq,
    cdInfMod_not_balanced ha hb v hv γ hγv q hq⟩
  · show (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup = _
    rw [range_realBasis]
  · show (Submodule.span ℤ (Set.range (realBasis ha hb _ _))).toAddSubgroup = _
    rw [range_realBasis]

end CD

section ClassNumberOne

/-- The generators of `O13`. -/
def v13 : Fin 4 → B13 := ![g13_0, g13_1, g13_2, g13_3]

theorem span_v13 : Submodule.span ℤ (Set.range v13) = O13 := by
  rw [O13, v13]
  congr 1
  ext x
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]

/-- **At `q' = 13`**: the Čerednik–Drinfeld modification of `O13` by its `γ`, balanced with `∞` as a leg at scale `1/13`. -/
theorem cd_inf_thirteen : ∃ γ : B13ˣ, nrd (γ : B13) = 13 ∧ ∃ E : InfModification (Fin 4), IsCdInf v13 (γ : B13) 13 E := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨hmax, γ, hγ, h⟩ := gamma_thirteen
  rw [← span_v13] at hmax h
  exact ⟨γ, hγ, exists_cdInfMod (by norm_num) (by norm_num) v13 hmax.isOrder 13 γ (by rw [hγ]; norm_num) h⟩

/-- The generators of `Lam1 m`. -/
def vLam1 (m : ℤ) : Fin 4 → BB m := ![f0 m, f1 m, f2 m, f3 m]

theorem span_vLam1 (m : ℤ) : Submodule.span ℤ (Set.range (vLam1 m)) = Lam1 m := by
  rw [Lam1, vLam1]
  congr 1
  ext x
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]

/-- The generators of `Lam0 m`. -/
def vLam0 (m : ℤ) : Fin 4 → BA m := ![e0 m, e1 m, e2 m, e3 m]

theorem span_vLam0 (m : ℤ) : Submodule.span ℤ (Set.range (vLam0 m)) = Lam0 m := by
  rw [Lam0, vLam0]
  congr 1
  ext x
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_insert_iff]

/-- **At `q' = 3`**: the modification of `Lam1 0` by its `γ`, balanced with `∞` as a leg at scale `1/3`. -/
theorem cd_inf_three : ∃ γ : (BB 0)ˣ, nrd (γ : BB 0) = 3 ∧
    ∃ E : InfModification (Fin 4), IsCdInf (vLam1 0) (γ : BB 0) 3 E := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨hmax, γ, hγ, h⟩ := gamma_three
  rw [← span_vLam1] at hmax h
  exact ⟨γ, hγ, exists_cdInfMod (by norm_num) (by norm_num) (vLam1 0) hmax.isOrder 3 γ (by rw [hγ]; norm_num) h⟩

/-- **At `q' = 7`**: the modification of `Lam1 1` by its `γ`, balanced with `∞` as a leg at scale `1/7`. -/
theorem cd_inf_seven : ∃ γ : (BB 1)ˣ, nrd (γ : BB 1) = 7 ∧
    ∃ E : InfModification (Fin 4), IsCdInf (vLam1 1) (γ : BB 1) 7 E := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨hmax, γ, hγ, h⟩ := gamma_seven
  rw [← span_vLam1] at hmax h
  exact ⟨γ, hγ, exists_cdInfMod (by norm_num) (by norm_num) (vLam1 1) hmax.isOrder 7 γ (by rw [hγ]; norm_num) h⟩

/-- **At `q' = 5`**: the modification of `Lam0 1` by its `γ`, balanced with `∞` as a leg at scale `1/5`. -/
theorem cd_inf_five : ∃ γ : (BA 1)ˣ, nrd (γ : BA 1) = 5 ∧
    ∃ E : InfModification (Fin 4), IsCdInf (vLam0 1) (γ : BA 1) 5 E := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨hmax, γ, hγ, h⟩ := gamma_five
  rw [← span_vLam0] at hmax h
  exact ⟨γ, hγ, exists_cdInfMod (by norm_num) (by norm_num) (vLam0 1) hmax.isOrder 5 γ (by rw [hγ]; norm_num) h⟩

/-- The generators of the Hurwitz order. -/
def vHurwitz : Fin 4 → ℍ[ℚ, -1, -1] := fun i => toH (DesertOctavian.V172.hurwitzEmbed (Pi.single i 1))

/-- **At `q' = 2`**: the modification of the Hurwitz order by its `γ`, balanced with `∞` as a leg at scale `1/2`. -/
theorem cd_inf_two : ∃ γ : (ℍ[ℚ, -1, -1])ˣ, nrd (γ : ℍ[ℚ, -1, -1]) = 2 ∧
    ∃ E : InfModification (Fin 4), IsCdInf vHurwitz (γ : ℍ[ℚ, -1, -1]) 2 E := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨hmax, γ, hγ, h⟩ := gamma_two
  have hs : Submodule.span ℤ (Set.range vHurwitz) = hurwitzOrder := hurwitzOrder_eq_span.symm
  rw [← hs] at hmax h
  exact ⟨γ, hγ, exists_cdInfMod (by norm_num) (by norm_num) vHurwitz hmax.isOrder 2 γ (by rw [hγ]; norm_num) h⟩

end ClassNumberOne

section E8Inf

open RH.AbsoluteShtuka

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem relIndex_map_inf_left (H K : AddSubgroup V) (f : V →+ W) (hf : Function.Injective f) :
    (H.map f ⊓ K.map f).relIndex (H.map f) = (H ⊓ K).relIndex H := by
  rw [← AddSubgroup.map_inf_eq H K f hf, AddSubgroup.relIndex_map_map_of_injective _ _ hf]

theorem relIndex_map_inf_right (H K : AddSubgroup V) (f : V →+ W) (hf : Function.Injective f) :
    (H.map f ⊓ K.map f).relIndex (K.map f) = (H ⊓ K).relIndex K := by
  rw [← AddSubgroup.map_inf_eq H K f hf, AddSubgroup.relIndex_map_map_of_injective _ _ hf]

/-- **A modification read through an injective additive map**: the images of `L` and `L'`, the same legs; the indices
are unchanged (`mapLeg_down`, `mapLeg_up`). -/
def mapLeg (E : LegModification V) (f : V →+ W) (hf : Function.Injective f) : LegModification W where
  L := E.L.map f
  L' := E.L'.map f
  legs := E.legs
  legs_prime := E.legs_prime
  down_ne_zero := by rw [relIndex_map_inf_left E.L E.L' f hf]; exact E.down_ne_zero
  up_ne_zero := by rw [relIndex_map_inf_right E.L E.L' f hf]; exact E.up_ne_zero
  down_legs := by rw [relIndex_map_inf_left E.L E.L' f hf]; exact E.down_legs
  up_legs := by rw [relIndex_map_inf_right E.L E.L' f hf]; exact E.up_legs

theorem mapLeg_down (E : LegModification V) (f : V →+ W) (hf : Function.Injective f) :
    (mapLeg E f hf).down = E.down :=
  relIndex_map_inf_left E.L E.L' f hf

theorem mapLeg_up (E : LegModification V) (f : V →+ W) (hf : Function.Injective f) :
    (mapLeg E f hf).up = E.up :=
  relIndex_map_inf_right E.L E.L' f hf

/-- `ℚⁿ → ℝⁿ`. -/
def castR (n : ℕ) : (Fin n → ℚ) →+ (Fin n → ℝ) := AddMonoidHom.compLeft (Rat.castHom ℝ).toAddMonoidHom (Fin n)

theorem castR_apply (n : ℕ) (x : Fin n → ℚ) (i : Fin n) : castR n x i = (x i : ℝ) := rfl

theorem castR_injective (n : ℕ) : Function.Injective (castR n) := fun x y h => funext fun i => by
  have := congrFun h i
  rw [castR_apply, castR_apply] at this
  exact_mod_cast this

/-- **The real lattice** of a subgroup of `ℚⁿ`: its image in `ℝⁿ`. -/
def realLat (n : ℕ) (H : AddSubgroup (Fin n → ℚ)) : Submodule ℤ (Fin n → ℝ) :=
  AddSubgroup.toIntSubmodule (H.map (castR n))

theorem mem_realLat {n : ℕ} {H : AddSubgroup (Fin n → ℚ)} {x : Fin n → ℝ} :
    x ∈ realLat n H ↔ ∃ y ∈ H, castR n y = x := by
  rw [realLat, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map]

/-- **Discrete**: a subgroup of `ℝⁿ` whose coordinates lie in `N⁻¹ℤ` sits in the lattice `N⁻¹ℤⁿ`. -/
theorem discreteTopology_of_int (n N : ℕ) (hN : 0 < N) (H : Submodule ℤ (Fin n → ℝ))
    (h : ∀ x ∈ H, ∃ z : Fin n → ℤ, ∀ i, (N : ℝ) * x i = z i) : DiscreteTopology H := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN' : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero hN0
  let b := scaleBasis (Pi.basisFun ℝ (Fin n)) (N : ℝ)⁻¹ hN'
  refine DiscreteTopology.of_subset (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range b))) ?_
  intro x hx
  obtain ⟨z, hz⟩ := h x hx
  have hx' : x = ∑ i, z i • b i := by
    funext j
    have hj : x j = (z j : ℝ) * (N : ℝ)⁻¹ := by
      rw [← hz j]
      field_simp
    rw [hj, Finset.sum_apply]
    simp [b, scaleBasis_apply, Pi.single_apply, zsmul_eq_mul]
  rw [SetLike.mem_coe, hx']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Spanning**: a subgroup of `ℝⁿ` containing a fixed nonzero multiple of each basis vector spans. -/
theorem span_top_of_smul_single (n : ℕ) (H : Submodule ℤ (Fin n → ℝ)) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ i, c • (Pi.single i 1 : Fin n → ℝ) ∈ H) : Submodule.span ℝ (H : Set (Fin n → ℝ)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have e : (Pi.basisFun ℝ (Fin n)) i = c⁻¹ • (c • (Pi.single i 1 : Fin n → ℝ)) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, Pi.basisFun_apply]
  rw [SetLike.mem_coe, e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h i))

theorem e8_disc (p : ℕ) (hp : p.Prime) : DiscreteTopology (realLat 8 (e8Kneser p hp).L) := by
  refine discreteTopology_of_int 8 1 one_pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨u, -, rfl⟩ := AddSubgroup.mem_map.mp hy
  exact ⟨u, fun i => by simp [castR_apply, castVec]⟩

theorem e8_span (p : ℕ) (hp : p.Prime) :
    Submodule.span ℝ ((realLat 8 (e8Kneser p hp).L : Submodule ℤ (Fin 8 → ℝ)) : Set (Fin 8 → ℝ)) = ⊤ := by
  refine span_top_of_smul_single 8 _ 2 two_ne_zero fun i => mem_realLat.mpr
    ⟨castVec 8 ((2 : ℤ) • Pi.single i 1), ⟨_, two_smul_mem_cA _, rfl⟩, ?_⟩
  funext j
  rw [castR_apply]
  by_cases hij : j = i
  · subst hij
    simp [castVec]
  · simp [castVec, hij]

theorem e8_zlat (p : ℕ) (hp : p.Prime) :
    @IsZLattice ℝ _ _ _ _ (realLat 8 (e8Kneser p hp).L) (e8_disc p hp) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (e8_disc p hp) (e8_span p hp)

theorem e8_disc' (p : ℕ) (hp : p.Prime) : DiscreteTopology (realLat 8 (e8Kneser p hp).L') := by
  refine discreteTopology_of_int 8 p hp.pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨m, hm, k, rfl⟩ := ((e8Kneser p hp).mem_L'_iff).mp hy
  obtain ⟨um, -, rfl⟩ := AddSubgroup.mem_map.mp ((e8Kneser p hp).M_le_L hm)
  refine ⟨(p : ℤ) • um + k • e8V p, fun i => ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : (e8Kneser p hp).w = (p : ℚ)⁻¹ • castVec 8 (e8V p) := rfl
  have key : (p : ℚ) * (castVec 8 um + k • (e8Kneser p hp).w) i = ((p * um i + k * e8V p i : ℤ) : ℚ) := by
    rw [hw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [castVec, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom, smul_eq_mul,
      zsmul_eq_mul]
    push_cast
    field_simp
  have hz : ((((p : ℤ) • um + k • e8V p) i : ℤ) : ℝ) = (((p * um i + k * e8V p i : ℤ) : ℚ) : ℝ) := by
    simp
  rw [castR_apply, hz, ← key]
  push_cast
  ring

theorem e8_relIndex (p : ℕ) (hp : p.Prime) :
    ((realLat 8 (e8Kneser p hp).L).toAddSubgroup ⊓ (realLat 8 (e8Kneser p hp).L').toAddSubgroup).relIndex
      (realLat 8 (e8Kneser p hp).L).toAddSubgroup = p := by
  rw [realLat, realLat, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    relIndex_map_inf_left _ _ _ (castR_injective 8)]
  exact (e8Kneser p hp).down_eq

theorem e8_zlat' (p : ℕ) (hp : p.Prime) :
    @IsZLattice ℝ _ _ _ _ (realLat 8 (e8Kneser p hp).L') (e8_disc' p hp) := by
  refine @IsZLattice.mk ℝ _ _ _ _ _ (e8_disc' p hp) ?_
  have h := span_inf_eq_top (realLat 8 (e8Kneser p hp).L) (realLat 8 (e8Kneser p hp).L') (e8_span p hp)
    (by rw [e8_relIndex]; exact hp.ne_zero)
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun _ hx => (Submodule.mem_inf.mp hx).2

/-- **E8's Kneser step at `p`, with `∞` as a leg**: the lattices `E8` and its `p`-neighbour read in `ℝ⁸`, the leg `p`,
scale `1`. -/
noncomputable def e8InfMod (p : ℕ) (hp : p.Prime) : InfModification (Fin 8) where
  toLegModification := mapLeg (e8Kneser p hp).toLegModification (castR 8) (castR_injective 8)
  Lz := realLat 8 (e8Kneser p hp).L
  L'z := realLat 8 (e8Kneser p hp).L'
  discL := e8_disc p hp
  zlatL := e8_zlat p hp
  discL' := e8_disc' p hp
  zlatL' := e8_zlat' p hp
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := 1
  scale_pos := one_pos

theorem e8InfMod_down_up (p : ℕ) (hp : p.Prime) : (e8InfMod p hp).down = p ∧ (e8InfMod p hp).up = p := by
  obtain ⟨-, hd, hu, -⟩ := (e8Kneser p hp).kneser_shtuka
  exact ⟨(mapLeg_down (e8Kneser p hp).toLegModification (castR 8) (castR_injective 8)).trans hd,
    (mapLeg_up (e8Kneser p hp).toLegModification (castR 8) (castR_injective 8)).trans hu⟩

/-- **Balanced with `∞` as a leg, at scale `1`**: `E8` and its neighbour have the same covolume (both indices are `p`). -/
theorem e8InfMod_balancedInf (p : ℕ) (hp : p.Prime) : (e8InfMod p hp).BalancedInf := by
  rw [InfModification.balancedInf_iff, degChangeInf, RH.AbsoluteShtuka.LegModification.degChange]
  obtain ⟨hd, hu⟩ := e8InfMod_down_up p hp
  have hs : (e8InfMod p hp).scale = 1 := rfl
  rw [hd, hu, hs, Real.log_one]
  ring

/-- **E8 at `p` is an absolute shtuka with `∞` as a leg, with no hypothesis**: Kneser's step read in `ℝ⁸`, balanced at
`∞` at scale `1`, with the genus of rank 8 (one class, `e8Neighbours p` neighbours) as the moduli and its Frobenius
equation `globalHolonomy_rank8`. -/
noncomputable def e8ShtukaInf (p : ℕ) (hp : p.Prime) : AbsShtukaInf (Fin 8) where
  toInfModification := e8InfMod p hp
  leg := p
  legs_eq := rfl
  balancedInf := e8InfMod_balancedInf p hp
  moduli := ofGenus RH.GluedGenus.rank8
  cls _ := (0 : Fin 1)
  counted := e8Neighbours_pos p
  frobenius := RH.GluedGenus.globalHolonomy_rank8

/-- `e8ShtukaInf` is balanced both ways: at the finite leg (`down = up = p`) and with `∞` as a leg. -/
theorem e8ShtukaInf_balanced (p : ℕ) (hp : p.Prime) :
    (e8ShtukaInf p hp).Balanced ∧ degChangeInf (e8ShtukaInf p hp).toLegModification 8 1 = 0 := by
  obtain ⟨hd, hu⟩ := e8InfMod_down_up p hp
  refine ⟨(RH.AbsoluteShtuka.LegModification.balanced_iff _).mpr (hd.trans hu.symm), ?_⟩
  exact (e8ShtukaInf p hp).degChangeInf_eq_zero

end E8Inf

end RH.CdBalance
