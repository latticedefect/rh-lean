import Vendor.Whole.Dec14.CdBalance.CdCovolume
import Vendor.Whole.Dec14.CdBalance.CdGammaThirteen

/-!
# An absolute shtuka with `∞` as a leg

`RH.AbsoluteShtuka.AbsShtuka` asks for balance at the finite primes (`[L : L ⊓ L'] = [L' : L ⊓ L']`), which the
Čerednik–Drinfeld shift `R ↦ γR` misses by `2 log q`. Here `∞` is a leg and balance is read off the covolume:

* **the modification** (`InfModification`): real lattices `L' ≤ L` of `ℝ^ι` (spans of real bases), legs at the primes of
  the index, and a scale `c > 0` of the form at `∞` on `L'`;
* **balanced with `∞` as a leg** (`InfModification.BalancedInf`): `L` and `√c·L'` have the same covolume.
  `balancedInf_iff` shows this is `degChangeInf = 0`, by `degChangeInf_eq_log_covolume`;
* **the shtuka** (`AbsShtukaInf`): such a modification with one leg, balanced at `∞`, with the moduli, class map, count
  and Frobenius equation of `RH.AbsoluteShtuka.AbsShtuka` (`AbsShtukaInf.ofInf`);
* **Čerednik–Drinfeld** (`cdInfMod`, `exists_cdInfMod`): for a definite `ℍ[ℚ, a, b]`, an order `O = span ℤ v` and a `γ`
  with `nrd γ = q` prime and `γO ⊆ O`, the real lattices of `O` and `γO` with scale `q⁻¹` form a modification with
  `legs = {q}`, `down = q²` (covolume ratio), `up = 1`, balanced with `∞` as a leg and not at the finite legs;
* **at the class-number-one primes** (`cd_inf_two`, `cd_inf_three`, `cd_inf_five`, `cd_inf_seven`, `cd_inf_thirteen`):
  the `γ` of `gamma_two` … `gamma_thirteen` gives this modification for the Hurwitz order, `Lam1 0`, `Lam0 1`, `Lam1 1`
  and `O13`.

What is not built: the moduli and Frobenius equation of the quaternion class set (`AbsShtukaInf.ofInf` takes them as
inputs), the case where neither lattice contains the other, and the tie of the lattices to `GluedGenus`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders
open scoped Quaternion Pointwise

namespace RH.CdBalance

section InfShtuka

/-- **A modification with `∞` as a leg.** Real lattices `L' ≤ L` of `ℝ^ι`, spanned by real bases `w` and `v`, with finite
legs as in `LegModification` and a scale `c > 0` of the form at `∞` on `L'`. -/
structure InfModification (ι : Type*) [Fintype ι] [DecidableEq ι] extends
    RH.AbsoluteShtuka.LegModification (ι → ℝ) where
  v : Module.Basis ι ℝ (ι → ℝ)
  w : Module.Basis ι ℝ (ι → ℝ)
  L_eq : L = (Submodule.span ℤ (Set.range v)).toAddSubgroup
  L'_eq : L' = (Submodule.span ℤ (Set.range w)).toAddSubgroup
  le : Submodule.span ℤ (Set.range w) ≤ Submodule.span ℤ (Set.range v)
  scale : ℝ
  scale_pos : 0 < scale

namespace InfModification

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : InfModification ι)

/-- **Balanced with `∞` as a leg**: `L` and `√c·L'` have the same covolume. -/
def BalancedInf : Prop :=
  ZLattice.covolume (Submodule.span ℤ (Set.range E.v)) =
    ZLattice.covolume (Submodule.span ℤ (Set.range
      (scaleBasis E.w (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne')))

/-- **Covolume balance is `degChangeInf = 0`.** -/
theorem balancedInf_iff : E.BalancedInf ↔ degChangeInf E.toLegModification (Fintype.card ι) E.scale = 0 := by
  rw [degChangeInf_eq_log_covolume E.toLegModification E.v E.w E.L_eq E.L'_eq E.le E.scale E.scale_pos, sub_eq_zero]
  constructor
  · intro h
    rw [BalancedInf] at h
    rw [h]
  · intro h
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (ZLattice.covolume_pos (Submodule.span ℤ (Set.range E.v))))
      (Set.mem_Ioi.mpr (ZLattice.covolume_pos (Submodule.span ℤ (Set.range
        (scaleBasis E.w (Real.sqrt E.scale) (Real.sqrt_pos.mpr E.scale_pos).ne'))))) h

end InfModification

/-- **An absolute shtuka with `∞` as a leg.** A modification of real lattices with one finite leg, balanced with `∞` as a
leg, with the moduli, class map, count and Frobenius equation of `RH.AbsoluteShtuka.AbsShtuka`. -/
structure AbsShtukaInf (ι : Type*) [Fintype ι] [DecidableEq ι] extends InfModification ι where
  leg : ℕ
  legs_eq : legs = {leg}
  balancedInf : ZLattice.covolume (Submodule.span ℤ (Set.range v)) =
    ZLattice.covolume (Submodule.span ℤ (Set.range
      (scaleBasis w (Real.sqrt scale) (Real.sqrt_pos.mpr scale_pos).ne')))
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
  v := realBasis ha hb v hv
  w := realBasis ha hb (fun i => γ * v i)
    (det_coordMatrix_mulLeft_ne_zero v hv γ (by rw [hq]; exact_mod_cast hp.out.ne_zero))
  L_eq := rfl
  L'_eq := rfl
  le := cd_le ha hb v hv γ _ hγv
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
  rw [covolume_scaleBasis, covolume_realBasis_mulLeft ha hb v γ hv, hq]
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

end RH.CdBalance
