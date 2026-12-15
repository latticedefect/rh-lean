import Mathlib
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec14.CdBalance.CdShtuka
import Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Theorems.Thm_RH_GluedGenus_clSpectrum_of_count
import Theorems.Thm_RH_GluedGenus_globalHolonomy_rank16_of_count
import Theorems.Thm_RH_GluedGenus_mass_rank8
import Theorems.Thm_RH_GluedGenus_mass_rank16
import Theorems.Thm_RH_GluedGenus_balanced_rank8
import Theorems.Thm_RH_GluedGenus_siegelMass_sixteen
import Vendor.Whole.Dec15.FamilyNodes.FamilyNodes

/-!
# The global shtuka over `Spec ℤ ∪ {∞}`: one object, every rank of the family, every prime, `∞` a leg

Goal from the owner: "a single global shtuka over all of Spec ℤ ∪ {∞}". This file makes that object exact as a candidate
definition (`GlobalShtuka`) and builds it from exactly the open nodes (`globalShtuka_of_nodes`).

**The object** (`GlobalShtuka`, §6). At every rung `k ≥ 0`, rank `n = 8(k + 1)`:
* the bundle `E8^{k+1} ⊂ ℚⁿ` with `½ x · y` (`e8Rung`), glued one `E8` at a time by orthogonal sum (`glue`, §1);
* at every prime `p` a one-leg modification: Kneser's `p`-neighbour step (`rungStep`, §3), the step `e8Kneser p` of
  `RH.AbsoluteShtuka` in the first block glued with `k` unmodified copies of `E8` (`kneserGlue`, §2), read in `ℝⁿ` and
  balanced with `∞` as a leg by covolume (`rungInf`, `infModOf`, §4);
* the moduli (`Layer`, §5): a genus of rank `n` with Kneser's counts, reciprocity, Siegel's mass, the Frobenius equation
  `GlobalHolonomy`, and one isometry-invariant class map under which the leg at every prime is counted.
The member at `(k, p)` is an `RH.CdBalance.AbsShtukaInf` (`GlobalShtuka.member`); at rank 8 it is `e8ShtukaInf p`
literally (`GlobalShtuka.member_zero`, for every global shtuka); the rank-2 rung `gaussShtukaInf` rides along at the
primes `p ≡ 1 mod 4` (`GlobalShtuka.gaussMember`). Between ranks: the leg on rung `k + 1` is the leg on rung `k` glued
with `E8` (`rungStep_succ`), and the photon compresses (`photon_every_rank`).

**The reduction** (§7). `Nodes` bundles, at every rung `k ≥ 1`, exactly the open inputs (`RungNodes`): the genus with
Kneser's counts, reciprocity and Siegel's mass; the Frobenius-equation node (`HolonomyNode`: the family route
`RH.FamilyNodes.globalHolonomy_of_family_nodes`, the rank-16 count route `globalHolonomy_rank16_of_count`, or
`GlobalHolonomy` directly); and the class map with the leg counted at every prime. `globalShtuka_of_nodes` builds the
global shtuka from them. At rank 16 the count route needs only `WardBalanced16`, `CountCL`, `DeligneDelta` and the
class map (`RungNodes.ofCount16`). The family route's `UnitaryTransfer` asks `b p = a p` with rational values; its
normalization against the real genera is unchecked (`FamilyRoute`).

**Unconditional** (§10, `unconditional`): the rank-8 layer and member, the rank-2 member, the leg at every rung and
every prime with its balance at `∞`, the gluing between rungs, and the photon part of the Frobenius equation at every
rank.

**Where it is weaker than the words** (§8, §9): `GluedGenus` is data. Without Siegel's mass the one-class photon genus
would satisfy every field of a layer at every rank (`photonGenus_fields`); the mass excludes it at rank 16
(`photonGenus_not_mass16`), not provably at every rank, and not every multi-class datum. That the moduli is the genus of
the actual lattices (`IsGenusOfLattices`, `GlobalShtuka.IsStrict`) is statable but open at every rank, rank 8 included,
so it is not a field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GlobalShtuka

open RH.AbsoluteShtuka RH.CdBalance RH.GluedGenus RH.ShtukaFamily RH.Rank16Holonomy

/- The grh-compact port (imported through `RH.FamilyNodes`) makes `Classical.decEq` an instance at priority 101. The
tree's shtukas (`e8ShtukaInf`, `gaussShtukaInf`) were elaborated with `instDecidableEqFin`; this keeps it here, so that
the rank-8 member is `e8ShtukaInf` literally. -/
attribute [local instance high] instDecidableEqFin

/- The brief names both the namespace `RH.GlobalShtuka` and the structure `GlobalShtuka`. -/
set_option linter.dupNamespace false

/-! ## 1. Gluing lattices: the orthogonal sum `A ⊕ B ⊂ ℚ^{m+n}` -/

section Glue

variable {m n : ℕ}

/-- The first `m` coordinates of `ℚ^{m+n}`. -/
def restrL (m n : ℕ) : (Fin (m + n) → ℚ) →+ (Fin m → ℚ) where
  toFun x i := x (Fin.castAdd n i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The last `n` coordinates of `ℚ^{m+n}`. -/
def restrR (m n : ℕ) : (Fin (m + n) → ℚ) →+ (Fin n → ℚ) where
  toFun x i := x (Fin.natAdd m i)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem restrL_apply (x : Fin (m + n) → ℚ) (i : Fin m) : restrL m n x i = x (Fin.castAdd n i) := rfl

@[simp] theorem restrR_apply (x : Fin (m + n) → ℚ) (i : Fin n) : restrR m n x i = x (Fin.natAdd m i) := rfl

theorem restrL_append (a : Fin m → ℚ) (b : Fin n → ℚ) : restrL m n (Fin.append a b) = a :=
  funext fun i => Fin.append_left a b i

theorem restrR_append (a : Fin m → ℚ) (b : Fin n → ℚ) : restrR m n (Fin.append a b) = b :=
  funext fun i => Fin.append_right a b i

theorem append_restr (x : Fin (m + n) → ℚ) : Fin.append (restrL m n x) (restrR m n x) = x :=
  Fin.append_castAdd_natAdd

theorem restr_ext {x y : Fin (m + n) → ℚ} (hL : restrL m n x = restrL m n y) (hR : restrR m n x = restrR m n y) :
    x = y := by
  rw [← append_restr x, ← append_restr y, hL, hR]

theorem restrL_smul (c : ℚ) (x : Fin (m + n) → ℚ) : restrL m n (c • x) = c • restrL m n x := rfl

theorem restrR_smul (c : ℚ) (x : Fin (m + n) → ℚ) : restrR m n (c • x) = c • restrR m n x := rfl

/-- **The dot product splits over the two blocks.** -/
theorem dot_split (x y : Fin (m + n) → ℚ) :
    x ⬝ᵥ y = restrL m n x ⬝ᵥ restrL m n y + restrR m n x ⬝ᵥ restrR m n y := by
  simp only [dotProduct, Fin.sum_univ_add, restrL_apply, restrR_apply]

/-- **`½ x · y` splits over the two blocks**: the sum is orthogonal. -/
theorem halfDot_split (x y : Fin (m + n) → ℚ) :
    halfDot (m + n) x y = halfDot m (restrL m n x) (restrL m n y) + halfDot n (restrR m n x) (restrR m n y) := by
  rw [halfDot_apply, halfDot_apply, halfDot_apply, dot_split, add_div]

/-- **The orthogonal sum `A ⊕ B ⊂ ℚ^{m+n}`**: the vectors whose first `m` coordinates lie in `A` and last `n` in `B`.
With `½ x · y` the two blocks are orthogonal (`halfDot_split`). -/
def glue (A : AddSubgroup (Fin m → ℚ)) (B : AddSubgroup (Fin n → ℚ)) : AddSubgroup (Fin (m + n) → ℚ) :=
  A.comap (restrL m n) ⊓ B.comap (restrR m n)

theorem mem_glue {A : AddSubgroup (Fin m → ℚ)} {B : AddSubgroup (Fin n → ℚ)} {x : Fin (m + n) → ℚ} :
    x ∈ glue A B ↔ restrL m n x ∈ A ∧ restrR m n x ∈ B :=
  Iff.rfl

theorem append_mem_glue {A : AddSubgroup (Fin m → ℚ)} {B : AddSubgroup (Fin n → ℚ)} {a : Fin m → ℚ}
    {b : Fin n → ℚ} : Fin.append a b ∈ glue A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_glue, restrL_append, restrR_append]

theorem glue_isIntegral {A : AddSubgroup (Fin m → ℚ)} {B : AddSubgroup (Fin n → ℚ)}
    (hA : RH.AbsoluteShtuka.IsIntegral (halfDot m) A) (hB : RH.AbsoluteShtuka.IsIntegral (halfDot n) B) :
    RH.AbsoluteShtuka.IsIntegral (halfDot (m + n)) (glue A B) := by
  intro x hx y hy
  obtain ⟨z₁, h₁⟩ := hA _ hx.1 _ hy.1
  obtain ⟨z₂, h₂⟩ := hB _ hx.2 _ hy.2
  exact ⟨z₁ + z₂, by rw [halfDot_split, h₁, h₂]; push_cast; ring⟩

theorem glue_isEven {A : AddSubgroup (Fin m → ℚ)} {B : AddSubgroup (Fin n → ℚ)}
    (hA : RH.AbsoluteShtuka.IsEven (halfDot m) A) (hB : RH.AbsoluteShtuka.IsEven (halfDot n) B) :
    RH.AbsoluteShtuka.IsEven (halfDot (m + n)) (glue A B) := by
  intro x hx
  obtain ⟨z₁, h₁⟩ := hA _ hx.1
  obtain ⟨z₂, h₂⟩ := hB _ hx.2
  exact ⟨z₁ + z₂, by rw [halfDot_split, h₁, h₂]; push_cast; ring⟩

theorem halfDot_zero (k : ℕ) : halfDot k (0 : Fin k → ℚ) 0 = 0 := by
  rw [halfDot_apply, zero_dotProduct, zero_div]

end Glue

/-! ## 2. Kneser's step glued with an unmodified lattice -/

section KneserGlue

variable {m n : ℕ}

/-- **Kneser's step glued with an unmodified lattice.** For a Kneser step `K` of `L ⊂ ℚᵐ` at `p` and an integral even
`B ⊂ ℚⁿ`, the step of `L ⊕ B` at `p` along `v ⊕ 0` (with `y ⊕ 0`). Its `M` is `M_K ⊕ B` (`kneserGlue_M`) and its
neighbour is `L'_K ⊕ B` (`kneserGlue_L'`): the modification of the sum is the modification of `L` with `B` carried
along. -/
def kneserGlue (K : KneserData (halfDot m)) (B : AddSubgroup (Fin n → ℚ))
    (hBi : RH.AbsoluteShtuka.IsIntegral (halfDot n) B) (hBe : RH.AbsoluteShtuka.IsEven (halfDot n) B) :
    KneserData (halfDot (m + n)) where
  L := glue K.L B
  p := K.p
  hp := K.hp
  v := Fin.append K.v 0
  y := Fin.append K.y 0
  hv := append_mem_glue.2 ⟨K.hv, B.zero_mem⟩
  hy := append_mem_glue.2 ⟨K.hy, B.zero_mem⟩
  hyv := by rw [halfDot_split, restrL_append, restrL_append, restrR_append, restrR_append, K.hyv, halfDot_zero,
    add_zero]
  hvv := by
    obtain ⟨z, hz⟩ := K.hvv
    exact ⟨z, by rw [halfDot_split, restrL_append, restrR_append, hz, halfDot_zero, add_zero]⟩
  symm := halfDot_symm (m + n)
  integral := glue_isIntegral K.integral hBi
  even := glue_isEven K.even hBe

variable (K : KneserData (halfDot m)) (B : AddSubgroup (Fin n → ℚ))
  (hBi : RH.AbsoluteShtuka.IsIntegral (halfDot n) B) (hBe : RH.AbsoluteShtuka.IsEven (halfDot n) B)

theorem kneserGlue_L : (kneserGlue K B hBi hBe).L = glue K.L B := rfl

theorem kneserGlue_p : (kneserGlue K B hBi hBe).p = K.p := rfl

/-- **`M` of the glued step is `M_K ⊕ B`.** -/
theorem kneserGlue_M : (kneserGlue K B hBi hBe).M = glue K.M B := by
  ext x
  show (x ∈ glue K.L B ∧ ∃ z : ℤ, halfDot (m + n) x (Fin.append K.v 0) = (K.p : ℚ) * z) ↔
    (restrL m n x ∈ K.L ∧ ∃ z : ℤ, halfDot m (restrL m n x) K.v = (K.p : ℚ) * z) ∧ restrR m n x ∈ B
  rw [halfDot_split, restrL_append, restrR_append, map_zero, add_zero, mem_glue]
  tauto

theorem kneserGlue_w : (kneserGlue K B hBi hBe).w = Fin.append K.w 0 := by
  refine restr_ext ?_ ?_
  · rw [restrL_append]
    exact congrArg (fun u => ((K.p : ℚ))⁻¹ • u) (restrL_append K.v (0 : Fin n → ℚ))
  · rw [restrR_append]
    show ((K.p : ℚ))⁻¹ • restrR m n (Fin.append K.v 0) = 0
    rw [restrR_append, smul_zero]

/-- **The neighbour of the glued step is `L'_K ⊕ B`.** -/
theorem kneserGlue_L' : (kneserGlue K B hBi hBe).L' = glue K.L' B := by
  ext x
  rw [(kneserGlue K B hBi hBe).mem_L'_iff, kneserGlue_M, mem_glue, K.mem_L'_iff, kneserGlue_w]
  constructor
  · rintro ⟨y, hy, k, rfl⟩
    rw [mem_glue] at hy
    refine ⟨⟨restrL m n y, hy.1, k, ?_⟩, ?_⟩
    · rw [map_add, map_zsmul, restrL_append]
    · rw [map_add, map_zsmul, restrR_append, zsmul_zero, add_zero]
      exact hy.2
  · rintro ⟨⟨y, hy, k, hk⟩, hB⟩
    refine ⟨Fin.append y (restrR m n x), append_mem_glue.2 ⟨hy, hB⟩, k, restr_ext ?_ ?_⟩
    · rw [map_add, map_zsmul, restrL_append, restrL_append, hk]
    · rw [map_add, map_zsmul, restrR_append, restrR_append, zsmul_zero, add_zero]

end KneserGlue

/-! ## 3. The bundle at every rung: `E8^{k+1}`, glued one `E8` at a time, and its Kneser step at every prime -/

/-- **The bundle at rung `k`**: `E8^{k+1} ⊂ ℚ^{8(k+1)}`, `E8 = cA` (Construction A of the Hamming code, the tree's
`RH.AbsoluteShtuka.e8`) at `k = 0`, and `E8^{k+2} = E8^{k+1} ⊕ E8`. -/
def e8Rung : (k : ℕ) → AddSubgroup (Fin (8 * (k + 1)) → ℚ)
  | 0 => e8
  | k + 1 => glue (e8Rung k) e8

theorem e8Rung_zero : e8Rung 0 = e8 := rfl

/-- **The gluing of rung `k` with `E8` is rung `k + 1`.** -/
theorem e8Rung_succ (k : ℕ) : e8Rung (k + 1) = glue (e8Rung k) e8 := rfl

/-- **The leg at `p` on rung `k`**: Kneser's step of `E8` at `p` (`e8Kneser`) in the first block, glued with `k`
unmodified copies of `E8`. -/
def rungStep : (k : ℕ) → (p : ℕ) → p.Prime → KneserData (halfDot (8 * (k + 1)))
  | 0, p, hp => e8Kneser p hp
  | k + 1, p, hp => kneserGlue (rungStep k p hp) e8 e8_integral e8_even

theorem rungStep_L : ∀ (k p : ℕ) (hp : p.Prime), (rungStep k p hp).L = e8Rung k
  | 0, _, _ => rfl
  | k + 1, p, hp => by
    show glue (rungStep k p hp).L e8 = glue (e8Rung k) e8
    rw [rungStep_L k p hp]

theorem rungStep_p : ∀ (k p : ℕ) (hp : p.Prime), (rungStep k p hp).p = p
  | 0, _, _ => rfl
  | k + 1, p, hp => rungStep_p k p hp

/-- **The leg on rung `k + 1` is the leg on rung `k` glued with `E8`**: `L`, `M` and `L'` all are. -/
theorem rungStep_succ (k p : ℕ) (hp : p.Prime) :
    (rungStep (k + 1) p hp).L = glue (rungStep k p hp).L e8 ∧
      (rungStep (k + 1) p hp).M = glue (rungStep k p hp).M e8 ∧
      (rungStep (k + 1) p hp).L' = glue (rungStep k p hp).L' e8 :=
  ⟨rfl, kneserGlue_M _ _ _ _, kneserGlue_L' _ _ _ _⟩

/-! ## 4. The leg with `∞`: a Kneser step read in `ℝⁿ`, balanced by covolume -/

section Inf

variable {n : ℕ}

/-- A subgroup of `ℚⁿ` with integer coordinates. -/
def IntCoords (L : AddSubgroup (Fin n → ℚ)) : Prop := ∀ x ∈ L, ∀ i, ∃ z : ℤ, x i = z

/-- A subgroup of `ℚⁿ` containing `2eᵢ` for every `i`. -/
def TwoSpans (L : AddSubgroup (Fin n → ℚ)) : Prop := ∀ i, (2 : ℚ) • (Pi.single i 1 : Fin n → ℚ) ∈ L

theorem disc_of_intCoords {L : AddSubgroup (Fin n → ℚ)} (h : IntCoords L) : DiscreteTopology (realLat n L) := by
  refine discreteTopology_of_int n 1 one_pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  choose z hz using h y hy
  exact ⟨z, fun i => by rw [castR_apply, hz i]; push_cast; ring⟩

theorem span_of_twoSpans {L : AddSubgroup (Fin n → ℚ)} (h : TwoSpans L) :
    Submodule.span ℝ ((realLat n L : Submodule ℤ (Fin n → ℝ)) : Set (Fin n → ℝ)) = ⊤ := by
  refine span_top_of_smul_single n _ 2 two_ne_zero fun i => mem_realLat.mpr ⟨_, h i, ?_⟩
  funext j
  rw [castR_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij]

variable (K : KneserData (halfDot n))

theorem disc_L' (hi : IntCoords K.L) : DiscreteTopology (realLat n K.L') := by
  refine discreteTopology_of_int n K.p K.hp.pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨u, hu, k, rfl⟩ := K.mem_L'_iff.mp hy
  choose zu hzu using hi u (K.M_le_L hu)
  choose zv hzv using hi K.v K.hv
  refine ⟨fun i => (K.p : ℤ) * zu i + k * zv i, fun i => ?_⟩
  have hp0 : (K.p : ℚ) ≠ 0 := K.p_ne_zero
  have key : (K.p : ℚ) * (u + k • K.w) i = ((K.p * zu i + k * zv i : ℤ) : ℚ) := by
    rw [Pi.add_apply, Pi.smul_apply, KneserData.w, Pi.smul_apply, hzu i, hzv i, zsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
  rw [castR_apply]
  exact_mod_cast key

theorem relIndex_real :
    ((realLat n K.L).toAddSubgroup ⊓ (realLat n K.L').toAddSubgroup).relIndex (realLat n K.L).toAddSubgroup = K.p := by
  rw [realLat, realLat, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    relIndex_map_inf_left _ _ _ (castR_injective n)]
  exact K.down_eq

theorem zlat_L (hi : IntCoords K.L) (hs : TwoSpans K.L) :
    @IsZLattice ℝ _ _ _ _ (realLat n K.L) (disc_of_intCoords hi) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (disc_of_intCoords hi) (span_of_twoSpans hs)

theorem zlat_L' (hi : IntCoords K.L) (hs : TwoSpans K.L) :
    @IsZLattice ℝ _ _ _ _ (realLat n K.L') (disc_L' K hi) := by
  refine @IsZLattice.mk ℝ _ _ _ _ _ (disc_L' K hi) ?_
  have h := span_inf_eq_top (realLat n K.L) (realLat n K.L') (span_of_twoSpans hs)
    (by rw [relIndex_real]; exact K.hp.ne_zero)
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun _ hx => (Submodule.mem_inf.mp hx).2

/-- **A Kneser step with `∞` as a leg**: `L` and its neighbour `L'` read in `ℝⁿ` (`realLat`), the leg `p`, scale `1`.
For `K = e8Kneser p` it is `RH.CdBalance.e8InfMod p` (`rungInf_zero`). -/
def infModOf (hi : IntCoords K.L) (hs : TwoSpans K.L) : InfModification (Fin n) where
  toLegModification := mapLeg K.toLegModification (castR n) (castR_injective n)
  Lz := realLat n K.L
  L'z := realLat n K.L'
  discL := disc_of_intCoords hi
  zlatL := zlat_L K hi hs
  discL' := disc_L' K hi
  zlatL' := zlat_L' K hi hs
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := 1
  scale_pos := one_pos

variable (hi : IntCoords K.L) (hs : TwoSpans K.L)

theorem infModOf_down_up : (infModOf K hi hs).down = K.p ∧ (infModOf K hi hs).up = K.p :=
  ⟨(mapLeg_down K.toLegModification (castR n) (castR_injective n)).trans K.down_eq,
    (mapLeg_up K.toLegModification (castR n) (castR_injective n)).trans K.up_eq⟩

theorem infModOf_legs : (infModOf K hi hs).legs = {K.p} := rfl

/-- **Balanced with `∞` as a leg, at scale `1`**: both indices are `p`, so `covol L = covol L'`. -/
theorem infModOf_balancedInf : (infModOf K hi hs).BalancedInf := by
  rw [InfModification.balancedInf_iff, degChangeInf, LegModification.degChange]
  obtain ⟨hd, hu⟩ := infModOf_down_up K hi hs
  have hs1 : (infModOf K hi hs).scale = 1 := rfl
  rw [hd, hu, hs1, Real.log_one]
  ring

end Inf

section RungLattice

variable {m n : ℕ}

theorem e8_intCoords : IntCoords e8 := by
  rintro _ ⟨a, -, rfl⟩ i
  exact ⟨a i, rfl⟩

theorem e8_twoSpans : TwoSpans e8 := by
  intro i
  refine ⟨(2 : ℤ) • Pi.single i 1, two_smul_mem_cA _, ?_⟩
  funext j
  by_cases hij : j = i
  · subst hij
    simp [castVec]
  · simp [castVec, hij]

theorem glue_intCoords {A : AddSubgroup (Fin m → ℚ)} {B : AddSubgroup (Fin n → ℚ)} (hA : IntCoords A)
    (hB : IntCoords B) : IntCoords (glue A B) := by
  intro x hx i
  induction i using Fin.addCases with
  | left j => exact hA _ hx.1 j
  | right j => exact hB _ hx.2 j

theorem castAdd_ne_natAdd (i : Fin m) (j : Fin n) : Fin.natAdd m j ≠ Fin.castAdd n i := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := i.isLt
  simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
  omega

theorem restr_single_castAdd (i : Fin m) (c : ℚ) :
    restrL m n (Pi.single (Fin.castAdd n i) c) = Pi.single i c ∧ restrR m n (Pi.single (Fin.castAdd n i) c) = 0 := by
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · simp [Pi.single_apply]
  · simp [castAdd_ne_natAdd i t]

theorem restr_single_natAdd (j : Fin n) (c : ℚ) :
    restrL m n (Pi.single (Fin.natAdd m j) c) = 0 ∧ restrR m n (Pi.single (Fin.natAdd m j) c) = Pi.single j c := by
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · simp [(castAdd_ne_natAdd t j).symm]
  · simp [Pi.single_apply]

theorem glue_twoSpans {A : AddSubgroup (Fin m → ℚ)} {B : AddSubgroup (Fin n → ℚ)} (hA : TwoSpans A)
    (hB : TwoSpans B) : TwoSpans (glue A B) := by
  intro i
  induction i using Fin.addCases with
  | left j =>
    refine ⟨?_, ?_⟩
    · show restrL m n ((2 : ℚ) • Pi.single (Fin.castAdd n j) 1) ∈ A
      rw [restrL_smul, (restr_single_castAdd j 1).1]
      exact hA j
    · show restrR m n ((2 : ℚ) • Pi.single (Fin.castAdd n j) 1) ∈ B
      rw [restrR_smul, (restr_single_castAdd j 1).2, smul_zero]
      exact B.zero_mem
  | right j =>
    refine ⟨?_, ?_⟩
    · show restrL m n ((2 : ℚ) • Pi.single (Fin.natAdd m j) 1) ∈ A
      rw [restrL_smul, (restr_single_natAdd j 1).1, smul_zero]
      exact A.zero_mem
    · show restrR m n ((2 : ℚ) • Pi.single (Fin.natAdd m j) 1) ∈ B
      rw [restrR_smul, (restr_single_natAdd j 1).2]
      exact hB j

theorem e8Rung_intCoords : ∀ k, IntCoords (e8Rung k)
  | 0 => e8_intCoords
  | k + 1 => glue_intCoords (e8Rung_intCoords k) e8_intCoords

theorem e8Rung_twoSpans : ∀ k, TwoSpans (e8Rung k)
  | 0 => e8_twoSpans
  | k + 1 => glue_twoSpans (e8Rung_twoSpans k) e8_twoSpans

/-- **`E8^{k+1}` is integral for `½ x · y`.** -/
theorem e8Rung_integral : ∀ k, RH.AbsoluteShtuka.IsIntegral (halfDot (8 * (k + 1))) (e8Rung k)
  | 0 => e8_integral
  | k + 1 => glue_isIntegral (e8Rung_integral k) e8_integral

/-- **`E8^{k+1}` is even for `½ x · y`.** -/
theorem e8Rung_even : ∀ k, RH.AbsoluteShtuka.IsEven (halfDot (8 * (k + 1))) (e8Rung k)
  | 0 => e8_even
  | k + 1 => glue_isEven (e8Rung_even k) e8_even

end RungLattice

/-- **The leg at `p` on rung `k`, with `∞` as a leg**: Kneser's step of `E8^{k+1}` at `p` (`rungStep`) read in
`ℝ^{8(k+1)}`, scale `1`. -/
def rungInf (k p : ℕ) (hp : p.Prime) : InfModification (Fin (8 * (k + 1))) :=
  infModOf (rungStep k p hp) (by rw [rungStep_L]; exact e8Rung_intCoords k)
    (by rw [rungStep_L]; exact e8Rung_twoSpans k)

/-- **At rung `0` the leg is `e8InfMod`, literally.** -/
theorem rungInf_zero (p : ℕ) (hp : p.Prime) : rungInf 0 p hp = e8InfMod p hp := rfl

theorem rungInf_legs (k p : ℕ) (hp : p.Prime) : (rungInf k p hp).legs = {p} := by
  rw [rungInf, infModOf_legs, rungStep_p]

theorem rungInf_down_up (k p : ℕ) (hp : p.Prime) : (rungInf k p hp).down = p ∧ (rungInf k p hp).up = p := by
  have h := infModOf_down_up (rungStep k p hp) (by rw [rungStep_L]; exact e8Rung_intCoords k)
    (by rw [rungStep_L]; exact e8Rung_twoSpans k)
  rw [rungStep_p] at h
  exact h

theorem rungInf_balancedInf (k p : ℕ) (hp : p.Prime) : (rungInf k p hp).BalancedInf :=
  infModOf_balancedInf _ _ _

theorem rungInf_Lz (k p : ℕ) (hp : p.Prime) : (rungInf k p hp).Lz = realLat _ (e8Rung k) := by
  rw [← rungStep_L k p hp]
  rfl

theorem rungInf_L'z (k p : ℕ) (hp : p.Prime) : (rungInf k p hp).L'z = realLat _ (rungStep k p hp).L' := rfl

/-! ## 5. The moduli at every rung: the layer -/

/-- `L₂` is the image of `L₁` under a linear isometry of `ℝⁿ` for the dot product. -/
def Isometric {n : ℕ} (L₁ L₂ : AddSubgroup (Fin n → ℝ)) : Prop :=
  ∃ g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
    L₂ = L₁.map (g : (Fin n → ℝ) →+ (Fin n → ℝ))

/-- **The layer of the global shtuka at rung `k`** (rank `n = 8(k + 1)`): the moduli over the bundle `E8^{k+1}`, its
Frobenius equation, and one class map through which the leg at every prime is counted.
* `genus`: a glued genus of rank `n`, at least one class, Kneser's count `photonCount n p` at every class and prime
  (`RH.ShtukaFamily.Shtuka (k + 1)`);
* `reciprocal`: `nbr p i j · |Aut j| = nbr p j i · |Aut i|` at every prime (Kneser, Eichler);
* `mass`: Siegel's mass formula `Σᵢ 1/|Aut i| = siegelMass n`;
* `holonomy`: the Frobenius equation of the moduli, `GlobalHolonomy` (`frobeniusEquation_ofGenus`);
* `cls`: a map from the real lattices of `ℝⁿ` to the classes, constant on isometry classes (`cls_isometric`);
* `counted`: at every prime `p` the leg `rungInf k p` is a counted `p`-neighbour: `nbr p (cls L) (cls L'_p) > 0`.

`GluedGenus` is data. `reciprocal` and `mass` are here so that the genus cannot be the one-class photon genus at rank 16
(`photonGenus_not_mass16`): without `mass`, that genus satisfies every other field at every rank (`photonLayer`). -/
structure Layer (k : ℕ) where
  genus : Shtuka (k + 1)
  reciprocal : RH.GluedGenus.Balanced genus.G
  mass : genus.G.mass = siegelMass (8 * (k + 1))
  holonomy : GlobalHolonomy genus.G
  cls : AddSubgroup (Fin (8 * (k + 1)) → ℝ) → genus.G.ι
  cls_isometric : ∀ L₁ L₂, Isometric L₁ L₂ → cls L₁ = cls L₂
  counted : ∀ p (hp : p.Prime), 0 < genus.G.nbr p (cls (rungInf k p hp).L) (cls (rungInf k p hp).L')

/-- **The member of a layer at the prime `p`**: the leg `rungInf k p` (one finite leg `p`, balanced with `∞` as a leg)
with the layer's genus as moduli, its class map, count and Frobenius equation: an `AbsShtukaInf`. -/
def Layer.member {k : ℕ} (Λ : Layer k) (p : ℕ) (hp : p.Prime) : AbsShtukaInf (Fin (8 * (k + 1))) where
  toInfModification := rungInf k p hp
  leg := p
  legs_eq := rungInf_legs k p hp
  balancedInf := rungInf_balancedInf k p hp
  moduli := ofGenus Λ.genus.G
  cls := Λ.cls
  counted := Λ.counted p hp
  frobenius := Λ.holonomy

/-- **The layer at rank 8, with no hypothesis**: the genus of `E8` (`rank8`, one class), reciprocity and the mass
formula (`balanced_rank8`, `mass_rank8`), its Frobenius equation (`globalHolonomy_rank8`), the constant class map. -/
def e8Layer : Layer 0 where
  genus := shtukaOne
  reciprocal := balanced_rank8
  mass := mass_rank8
  holonomy := globalHolonomy_rank8
  cls _ := (0 : Fin 1)
  cls_isometric _ _ _ := rfl
  counted p _ := e8Neighbours_pos p

/-- **The rank-8 member is `e8ShtukaInf`, literally.** -/
theorem e8Layer_member (p : ℕ) (hp : p.Prime) : e8Layer.member p hp = e8ShtukaInf p hp := rfl

/-! ## 6. The global shtuka -/

/-- **The global shtuka over `Spec ℤ ∪ {∞}`: a candidate definition.** No definition of a global shtuka over a number
field is published; this is one, assembled from the tree. For every rung `k ≥ 0`, of rank `n = 8(k + 1)`:

* **the bundle** `E8^{k+1} ⊂ ℚⁿ` with `½ x · y` (`e8Rung`): `E8 = cA`, Construction A of the Hamming code, and
  `E8^{k+2} = E8^{k+1} ⊕ E8` (`e8Rung_succ`). It is fixed, not a field.
* **the leg at every prime `p`** (`rungInf k p`): Kneser's `p`-neighbour step of `E8^{k+1}` along the vector of
  `e8Kneser p` in the first block. `L ⊇ M ⊆ L'` with `[L : M] = [L' : M] = p`, one finite leg `p`, read in `ℝⁿ`
  (`realLat`) and balanced with `∞` as a leg: `covol L = covol L'` at scale `1` (`rungInf_balancedInf`). Fixed, not a
  field.
* **the moduli and the Frobenius equation** (`layer k : Layer k`): a glued genus of rank `n` with Kneser's counts,
  reciprocity, Siegel's mass, `GlobalHolonomy`, and one isometry-invariant class map under which the leg at every prime
  is counted. At `k = 0` it is the genus of `E8` (`e8Layer`, no hypothesis); for `k ≥ 1` it is the field `upper`.

The member at `(k, p)` is an `AbsShtukaInf (Fin n)` (`member`), at `k = 0` literally `e8ShtukaInf p` (`member_zero`).
Between ranks: the leg on rung `k + 1` is the leg on rung `k` glued with an unmodified `E8` (`rungStep_succ`), and the
photon compresses, `R_{n+8} = (R_n ⊗ ε⁴) ⊕ (ε⁰ ⊕ ⋯ ⊕ ε³) ⊕ (ε^{n+3} ⊕ ⋯ ⊕ ε^{n+6})` (`photon_every_rank`). The
rank-2 rung `gaussShtukaInf` rides along at the primes `p ≡ 1 mod 4` (`gaussMember`); it has no leg at the other primes.

It is a candidate definition: the moduli is not required to be the genus of the actual lattices (`IsStrict`, statable
but open even at rank 8), and the legs at different primes are separate one-leg modifications of one bundle, not one
modification with every prime as a leg. -/
structure GlobalShtuka where
  upper : ∀ k, Layer (k + 1)

namespace GlobalShtuka

variable (G : GlobalShtuka)

/-- The layer at every rung: `e8Layer` at `0`, the field `upper` above. -/
def layer : ∀ k, Layer k
  | 0 => e8Layer
  | k + 1 => G.upper k

/-- **The member at rung `k` and prime `p`**: an absolute shtuka with `∞` as a leg, of rank `8(k + 1)`, leg `p`. -/
def member (k p : ℕ) (hp : p.Prime) : AbsShtukaInf (Fin (8 * (k + 1))) := (G.layer k).member p hp

/-- **The rank-2 member at a split prime**: `gaussShtukaInf`, the same for every global shtuka. -/
def gaussMember (_ : GlobalShtuka) (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) : AbsShtukaInf (Fin 2) :=
  RH.GaussianShtuka.gaussShtukaInf p hp hp1

/-- **The member at rank 8 is `e8ShtukaInf`, literally, for every global shtuka.** -/
theorem member_zero (p : ℕ) (hp : p.Prime) : G.member 0 p hp = e8ShtukaInf p hp := rfl

theorem gaussMember_eq (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) :
    G.gaussMember p hp hp1 = RH.GaussianShtuka.gaussShtukaInf p hp hp1 :=
  rfl

/-- **No Gaussian leg at an inert prime, with `∞` as a leg too**: an `AbsShtukaInf` with moduli `gaussModuli` has its
leg `≢ 3 mod 4`, since the one-leg count there is `1 + χ₄(p) = 0` (as `RH.GaussianShtuka.no_shtuka_inert`). -/
theorem gauss_no_inert_leg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : AbsShtukaInf ι)
    (h : S.moduli = RH.GaussianShtuka.gaussModuli) : S.leg % 4 ≠ 3 := by
  have key : ∀ M : LegModuli, M = RH.GaussianShtuka.gaussModuli → ∀ (n : ℕ) (i j : M.X),
      M.hecke n i j = RH.GaussianShtuka.gaussCount n := by
    rintro M rfl n i j
    rfl
  intro h3
  have hc := S.counted
  rw [key S.moduli h, RH.GaussianShtuka.gaussCount_three_mod_four h3] at hc
  exact lt_irrefl 0 hc

/-- **Every member, at every rung and every prime.** The leg is `p`, the only finite leg; both indices are `p`; it is
balanced with `∞` as a leg; its lattices are `E8^{k+1}` and its Kneser neighbour at `p`, in `ℝ^{8(k+1)}`; its moduli is
the layer's genus and its Frobenius equation is that genus's `GlobalHolonomy`. -/
theorem member_spec (k p : ℕ) (hp : p.Prime) :
    (G.member k p hp).leg = p ∧ (G.member k p hp).legs = {p} ∧ (G.member k p hp).down = p ∧
      (G.member k p hp).up = p ∧ (G.member k p hp).BalancedInf ∧
      degChangeInf (G.member k p hp).toLegModification (8 * (k + 1)) 1 = 0 ∧
      (G.member k p hp).Lz = realLat _ (e8Rung k) ∧ (G.member k p hp).L'z = realLat _ (rungStep k p hp).L' ∧
      (rungStep k p hp).L = e8Rung k ∧ (rungStep k p hp).p = p ∧
      (G.member k p hp).moduli = ofGenus (G.layer k).genus.G ∧ GlobalHolonomy (G.layer k).genus.G := by
  have h := (G.member k p hp).degChangeInf_eq_zero
  simp only [Fintype.card_fin] at h
  exact ⟨rfl, rungInf_legs k p hp, (rungInf_down_up k p hp).1, (rungInf_down_up k p hp).2,
    rungInf_balancedInf k p hp, h, rungInf_Lz k p hp, rfl, rungStep_L k p hp, rungStep_p k p hp, rfl,
    (G.layer k).holonomy⟩

end GlobalShtuka

/-! ## 7. The open inputs and the reduction -/

/-- **The family route to the Frobenius equation** (`RH.FamilyNodes.globalHolonomy_of_family_nodes`): at one prime
`ℓ`, over every `ℚ(√-D)` a unitary genus with `UnitaryTransfer` and grh-compact's theorem over `ℚ(√-D, ζ₅₀₄₀)`
(`UnitaryHolonomy5040`), `Twist5040`, and `ReducibleDescent`.

**Unchecked normalization.** `UnitaryTransfer` asks `b p = a p` with rational values. The family-nodes notes
(`intake/raw/plans_2026-12-15/family_nodes/NOTES.md`) flag, on paper, that the real hermitian genus has constant
eigenvalue `1 + ⋯ + p^{n−1}` against the orthogonal photon `1 + ⋯ + p^{n−2} + p^{n/2−1}`, so this route may be
unsatisfiable by the real genera. Not checked here. A reduction that only offered this route could be vacuous;
`HolonomyNode` therefore also takes `GlobalHolonomy` directly. -/
def FamilyRoute {k : ℕ} (S : Shtuka k) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime),
    (∀ D, Squarefree D → 0 < D → ∃ U : UnitaryGenus D, UnitaryTransfer S.G U ∧ UnitaryHolonomy5040 ℓ U) ∧
      Twist5040 ℓ S.G ∧ RH.FamilyNodes.ReducibleDescent ℓ S

/-- **The rank-16 count route** (`globalHolonomy_rank16_of_count`): the genus is `rank16 nbrOdd` with Ward and
reciprocity at every prime (`WardBalanced16`), the `D16⁺`-neighbour count of `E8 ⊕ E8` at every odd prime (`CountCL`),
and Deligne's `ρ_Δ` at one prime (`DeligneDelta`). -/
def CountRoute16 {k : ℕ} (S : Shtuka k) : Prop :=
  ∃ nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ, S.G = rank16 nbrOdd ∧ WardBalanced16 nbrOdd ∧ CountCL nbrOdd ∧
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), DeligneDelta ℓ

/-- **The Frobenius-equation node of a rung, three ways in.** The family route, the rank-16 count route, or
`GlobalHolonomy` itself. -/
inductive HolonomyNode {k : ℕ} (S : Shtuka k) : Prop
  | family : FamilyRoute S → HolonomyNode S
  | count16 : CountRoute16 S → HolonomyNode S
  | direct : GlobalHolonomy S.G → HolonomyNode S

/-- Each way in gives `GlobalHolonomy`. -/
theorem HolonomyNode.globalHolonomy {k : ℕ} {S : Shtuka k} (hk : 1 ≤ k) (h : HolonomyNode S) :
    GlobalHolonomy S.G := by
  rcases h with ⟨ℓ, hℓ, htr, htw, hred⟩ | ⟨nbrOdd, hG, hW, hC, ℓ, hℓ, hD⟩ | h
  · exact RH.FamilyNodes.globalHolonomy_of_family_nodes S hk ℓ htr htw hred
  · rw [hG]
    exact globalHolonomy_rank16_of_count nbrOdd hW hC ℓ hD
  · exact h

/-- The node is exactly `GlobalHolonomy`: the two routes are ways to discharge it, nothing more. -/
theorem holonomyNode_iff {k : ℕ} (S : Shtuka k) (hk : 1 ≤ k) : HolonomyNode S ↔ GlobalHolonomy S.G :=
  ⟨HolonomyNode.globalHolonomy hk, HolonomyNode.direct⟩

/-- **The open inputs at rung `k ≥ 1`** (rank `8(k + 1)`): the genus with Kneser's counts, reciprocity and Siegel's
mass; the Frobenius-equation node (`HolonomyNode`: the family route, whose `UnitaryTransfer` normalization is unchecked,
the rank-16 count route, or `GlobalHolonomy` directly); and the class map, isometry-invariant, with the leg counted at
every prime. -/
structure RungNodes (k : ℕ) where
  genus : Shtuka (k + 1)
  reciprocal : RH.GluedGenus.Balanced genus.G
  mass : genus.G.mass = siegelMass (8 * (k + 1))
  holonomy : HolonomyNode genus
  cls : AddSubgroup (Fin (8 * (k + 1)) → ℝ) → genus.G.ι
  cls_isometric : ∀ L₁ L₂, Isometric L₁ L₂ → cls L₁ = cls L₂
  counted : ∀ p (hp : p.Prime), 0 < genus.G.nbr p (cls (rungInf k p hp).L) (cls (rungInf k p hp).L')

/-- The layer of a rung from its nodes. -/
def RungNodes.toLayer {k : ℕ} (N : RungNodes k) : Layer k where
  genus := N.genus
  reciprocal := N.reciprocal
  mass := N.mass
  holonomy := N.holonomy.globalHolonomy (by omega)
  cls := N.cls
  cls_isometric := N.cls_isometric
  counted := N.counted

/-- **The rank-16 nodes through the count route.** From `nbrOdd` with `WardBalanced16` and `CountCL`, `DeligneDelta ℓ`,
and a class map: the genus is `shtukaTwo` (its Kneser count from `clSpectrum_of_count`), reciprocity is in
`WardBalanced16`, the mass is `mass_rank16`, the Frobenius node is the count route. So at rank 16 the open inputs are
`WardBalanced16`, `CountCL`, `DeligneDelta` and the class map. -/
def RungNodes.ofCount16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (cls : AddSubgroup (Fin 16 → ℝ) → Fin 2)
    (hiso : ∀ L₁ L₂, Isometric L₁ L₂ → cls L₁ = cls L₂)
    (hcount : ∀ p (hp : p.Prime), 0 < (rank16 nbrOdd).nbr p (cls (rungInf 1 p hp).L) (cls (rungInf 1 p hp).L')) :
    RungNodes 1 where
  genus := shtukaTwo nbrOdd (clSpectrum_of_count nbrOdd hW hC)
  reciprocal p hp := (hW p hp).2
  mass := mass_rank16 nbrOdd
  holonomy := .count16 ⟨nbrOdd, rfl, hW, hC, ℓ, inferInstance, hD⟩
  cls := cls
  cls_isometric := hiso
  counted := hcount

theorem ofCount16_genus (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (cls : AddSubgroup (Fin 16 → ℝ) → Fin 2)
    (hiso : ∀ L₁ L₂, Isometric L₁ L₂ → cls L₁ = cls L₂)
    (hcount : ∀ p (hp : p.Prime), 0 < (rank16 nbrOdd).nbr p (cls (rungInf 1 p hp).L) (cls (rungInf 1 p hp).L')) :
    (RungNodes.ofCount16 nbrOdd hW hC ℓ hD cls hiso hcount).genus.G = rank16 nbrOdd ∧
      GlobalHolonomy (RungNodes.ofCount16 nbrOdd hW hC ℓ hD cls hiso hcount).toLayer.genus.G :=
  ⟨rfl, (RungNodes.ofCount16 nbrOdd hW hC ℓ hD cls hiso hcount).toLayer.holonomy⟩

/-- **The open inputs of the global shtuka**: the nodes of every rung `k ≥ 1` (rank `16, 24, 32, …`). Rank 8 and the
rank-2 rung need none. -/
structure Nodes where
  rung : ∀ k, RungNodes (k + 1)

/-- **The reduction: the global shtuka from exactly the open nodes.** Everything else (the bundle `E8^{k+1}` at every
rung, Kneser's leg at every prime, balance with `∞` as a leg, the gluing between rungs, the rank-8 layer, the rank-2
rung) is proved. -/
def globalShtuka_of_nodes (N : Nodes) : GlobalShtuka := ⟨fun k => (N.rung k).toLayer⟩

/-- **What the reduction gives.** For every `N : Nodes`: at rank 8 the member is `e8ShtukaInf` at every prime; at every
rung `k ≥ 1` the moduli is the genus of `N`, its class map is `N`'s, and it satisfies the Frobenius equation; and every
member at every rung and prime is a one-leg modification of `E8^{k+1}` at `p`, balanced with `∞` as a leg. -/
theorem globalShtuka_of_nodes_spec (N : Nodes) :
    (∀ p (hp : p.Prime), (globalShtuka_of_nodes N).member 0 p hp = e8ShtukaInf p hp) ∧
    (∀ k, ((globalShtuka_of_nodes N).layer (k + 1)).genus = (N.rung k).genus ∧
      GlobalHolonomy ((globalShtuka_of_nodes N).layer (k + 1)).genus.G) ∧
    (∀ k p (hp : p.Prime), ((globalShtuka_of_nodes N).member k p hp).legs = {p} ∧
      ((globalShtuka_of_nodes N).member k p hp).BalancedInf ∧
      ((globalShtuka_of_nodes N).member k p hp).Lz = realLat _ (e8Rung k)) :=
  ⟨fun _ _ => rfl, fun k => ⟨rfl, ((globalShtuka_of_nodes N).layer (k + 1)).holonomy⟩,
    fun k p hp => ⟨rungInf_legs k p hp, rungInf_balancedInf k p hp, rungInf_Lz k p hp⟩⟩

/-! ## 8. The degenerate genus: what `mass` excludes -/

/-- **The one-class photon genus** of rank `8k`: one class, automorphism order `a`, `photonCount (8k) p` neighbours at
every prime, theta counts `0`. Data, not a lattice genus. -/
abbrev photonGenus (k a : ℕ) (ha : 0 < a) : Shtuka k where
  G :=
    { ι := Fin 1
      rank := 8 * k
      aut := fun _ => a
      aut_pos := fun _ => ha
      nbr := fun p _ _ => photonCount (8 * k) p
      theta := fun _ _ => 0 }
  rank_eq := rfl
  nonempty := ⟨0⟩
  kneser p _ i := by simp

theorem photonCount_pos (n : ℕ) {p : ℕ} (hp : 0 < p) : 0 < photonCount n p :=
  Nat.lt_of_lt_of_le (pow_pos hp _) (Nat.le_add_left _ _)

theorem photonGenus_balanced (k a : ℕ) (ha : 0 < a) : RH.GluedGenus.Balanced (photonGenus k a ha).G :=
  fun _ _ i j => by rw [Subsingleton.elim i j]

/-- **The photon genus satisfies the Frobenius equation, with no hypothesis**: its only eigensystem is the photon,
which `hasGaloisRep_photon` carries. -/
theorem photonGenus_holonomy (k a : ℕ) (ha : 0 < a) (hk : 1 ≤ k) : GlobalHolonomy (photonGenus k a ha).G := by
  intro f b hf
  obtain ⟨hf0, hfe⟩ := hf
  have h0 : f 0 ≠ 0 := fun h => hf0 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  refine HasGaloisRep.congr (fun p hp => ?_) (hasGaloisRep_photon (8 * k) (by omega))
  have h1 : ((heckeAt (photonGenus k a ha).G p).mulVec f) 0 = (photonCount (8 * k) p : ℚ) * f 0 := by
    simp [heckeAt, Matrix.mulVec, dotProduct, photonGenus]
  rw [hfe p hp, Pi.smul_apply, smul_eq_mul] at h1
  exact (mul_right_cancel₀ h0 h1).symm

/-- **The photon genus meets every field of a layer but `mass`, with no hypothesis**: reciprocity, Kneser's count, the
Frobenius equation, and a counted, isometry-invariant (constant) class map at every prime. -/
theorem photonGenus_fields (k a : ℕ) (ha : 0 < a) :
    RH.GluedGenus.Balanced (photonGenus (k + 1) a ha).G ∧ GlobalHolonomy (photonGenus (k + 1) a ha).G ∧
      ∀ p, p.Prime → 0 < (photonGenus (k + 1) a ha).G.nbr p 0 0 :=
  ⟨photonGenus_balanced _ a ha, photonGenus_holonomy _ a ha (by omega), fun _ hp => photonCount_pos _ hp.pos⟩

/-- **Without `mass`, a layer would be free.** If the photon genus met Siegel's mass at rank `8(k + 1)`, it would be a
layer: reciprocity, the Frobenius equation and the counted constant class map all hold for it with no hypothesis. -/
def photonLayer (k a : ℕ) (ha : 0 < a) (hmass : (photonGenus (k + 1) a ha).G.mass = siegelMass (8 * (k + 1))) :
    Layer k where
  genus := photonGenus (k + 1) a ha
  reciprocal := photonGenus_balanced (k + 1) a ha
  mass := hmass
  holonomy := photonGenus_holonomy (k + 1) a ha (by omega)
  cls _ := (0 : Fin 1)
  cls_isometric _ _ _ := rfl
  counted p hp := photonCount_pos _ hp.pos

/-- **At rank 16 `mass` excludes it**: no one-class photon genus has Siegel's mass `691 / 277667181515243520000`, since
`691` does not divide the denominator. -/
theorem photonGenus_not_mass16 (a : ℕ) (ha : 0 < a) : (photonGenus 2 a ha).G.mass ≠ siegelMass 16 := by
  rw [siegelMass_sixteen]
  intro h
  have hm : (photonGenus 2 a ha).G.mass = 1 / (a : ℚ) := by
    simp [RH.GluedGenus.mass, photonGenus]
  rw [hm] at h
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_eq_div_iff ha' (by norm_num)] at h
  have h1 : (277667181515243520000 : ℚ) = 691 * a := by linarith
  have h2 : (277667181515243520000 : ℕ) = 691 * a := by exact_mod_cast h1
  omega

/-! ## 9. The strict form: the moduli is the genus of the actual lattices (statable, open) -/

/-- `L` is an even unimodular lattice of `ℝⁿ` for `½ x · y`: `x · x ∈ 4ℤ` on `L`, and `L` is its own dual
`{x : x · y ∈ 2ℤ for all y ∈ L}` (self-duality forces `L` to be discrete and spanning). -/
def IsEvenUnimodular {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) : Prop :=
  (∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) ∧ ∀ x : Fin n → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L

/-- `L'` is a `p`-neighbour of `L`: `[L : L ⊓ L'] = [L' : L ⊓ L'] = p`. -/
def IsNeighbour {n : ℕ} (p : ℕ) (L L' : AddSubgroup (Fin n → ℝ)) : Prop :=
  (L ⊓ L').relIndex L = p ∧ (L ⊓ L').relIndex L' = p

/-- **The moduli is the genus of the actual lattices.** The class map is onto the classes from even unimodular
lattices of `ℝⁿ`, separates exactly the isometry classes, and the genus's data are the lattices' own: `aut` the order
of the isometry group, `theta i m` the number of vectors of norm `2m` (`x · x = 4m`), `nbr p i j` the number of even
unimodular `p`-neighbours in class `j`. Statable; not proved at any rank in the tree, rank 8 included (it needs `E8`'s
class number one, `|W(E8)|`, `Θ_{E8} = E₄` and Kneser's neighbour count of `E8`). -/
def IsGenusOfLattices {n : ℕ} (G : GluedGenus) (cls : AddSubgroup (Fin n → ℝ) → G.ι) : Prop :=
  G.rank = n ∧
  (∀ i, ∃ L, IsEvenUnimodular L ∧ cls L = i) ∧
  (∀ L₁ L₂, IsEvenUnimodular L₁ → IsEvenUnimodular L₂ → (cls L₁ = cls L₂ ↔ Isometric L₁ L₂)) ∧
  (∀ L, IsEvenUnimodular L → G.aut (cls L) =
    Nat.card {g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) //
      (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ L.map (g : (Fin n → ℝ) →+ (Fin n → ℝ)) = L}) ∧
  (∀ L, IsEvenUnimodular L → ∀ m, G.theta (cls L) m = Set.ncard {x | x ∈ L ∧ x ⬝ᵥ x = 4 * m}) ∧
  ∀ p, p.Prime → ∀ L, IsEvenUnimodular L → ∀ j,
    G.nbr p (cls L) j = Set.ncard {L' | IsEvenUnimodular L' ∧ IsNeighbour p L L' ∧ cls L' = j}

/-- **The strict global shtuka**: every layer's moduli is the genus of the actual lattices. Not a field of
`GlobalShtuka`: it is open at rank 8 too, so requiring it would make the rank-8 member conditional. -/
def GlobalShtuka.IsStrict (G : GlobalShtuka) : Prop :=
  ∀ k, IsGenusOfLattices (G.layer k).genus.G (G.layer k).cls

/-! ## 10. What is unconditional -/

/-- **The photon part of the Frobenius equation at every rung, with no hypothesis**: for every genus with Kneser's
count (so for every layer of every global shtuka), the constant function is an eigensystem of the moduli with eigenvalue
`photonCount (8(k + 1)) p`, and `R_{8(k+1)}` is a continuous Galois representation with those Frobenius traces; moving
up a rung is, at every element of the Galois group, the boost by `ε⁴` with four new modes at each end. -/
theorem photon_every_rank (k : ℕ) (S : Shtuka (k + 1)) :
    (ofGenus S.G).IsEigen (fun _ => 1) (fun p => (photonCount (8 * (k + 1)) p : ℚ)) ∧
    HasGaloisRep (ofGenus S.G).rank (fun p => (photonCount (8 * (k + 1)) p : ℚ)) ∧
    (∀ p, photonCount (8 * (k + 1 + 1)) p =
      p ^ 4 * photonCount (8 * (k + 1)) p + ∑ j ∈ Finset.range 4, p ^ j +
        ∑ j ∈ Finset.range 4, p ^ (8 * (k + 1) + 3 + j)) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup ℚ),
      Matrix.trace (diagCyc ℓ (photonExps (8 * (k + 1 + 1))) σ :
          Matrix (Fin (8 * (k + 1 + 1))) (Fin (8 * (k + 1 + 1))) (PadicAlgCl ℓ)) =
        ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ 4 *
            Matrix.trace (diagCyc ℓ (photonExps (8 * (k + 1))) σ :
              Matrix (Fin (8 * (k + 1))) (Fin (8 * (k + 1))) (PadicAlgCl ℓ)) +
          ∑ j ∈ Finset.range 4, ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ j +
          ∑ j ∈ Finset.range 4, ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) ^ (8 * (k + 1) + 3 + j)) :=
  ⟨isHeckeEigen_photon S, photon_woven S (by omega), photonCount_compress (by omega),
    fun ℓ _ σ => photon_compress_character ℓ (by omega) σ⟩

/-- **What the global shtuka has with no hypothesis.**
- Rank 8: the layer `e8Layer` is built, and its member at every prime is `e8ShtukaInf`, for every global shtuka.
- Rank 2: at every prime `p ≡ 1 mod 4` the member is `gaussShtukaInf`, for every global shtuka.
- Every rung `k`, every prime `p`: the leg is Kneser's step of `E8^{k+1}` at `p` (one finite leg `p`, both indices `p`),
  balanced with `∞` as a leg; `E8^{k+1}` is integral and even; and the leg on rung `k + 1` is the leg on rung `k` glued
  with `E8`.
- Every rung: the photon part of the Frobenius equation, and its compression (`photon_every_rank`). -/
theorem unconditional :
    (∀ p (hp : p.Prime), e8Layer.member p hp = e8ShtukaInf p hp) ∧
    (∀ (G : GlobalShtuka) p (hp : p.Prime), G.member 0 p hp = e8ShtukaInf p hp) ∧
    (∀ (G : GlobalShtuka) p (hp : p.Prime) (hp1 : p % 4 = 1),
      G.gaussMember p hp hp1 = RH.GaussianShtuka.gaussShtukaInf p hp hp1) ∧
    (∀ k p (hp : p.Prime), (rungInf k p hp).legs = {p} ∧ (rungInf k p hp).down = p ∧ (rungInf k p hp).up = p ∧
      (rungInf k p hp).BalancedInf ∧ (rungInf k p hp).Lz = realLat _ (e8Rung k) ∧
      (rungStep k p hp).L = e8Rung k ∧ (rungStep k p hp).L ⊓ (rungStep k p hp).L' = (rungStep k p hp).M) ∧
    (∀ k, RH.AbsoluteShtuka.IsIntegral (halfDot (8 * (k + 1))) (e8Rung k) ∧
      RH.AbsoluteShtuka.IsEven (halfDot (8 * (k + 1))) (e8Rung k) ∧ e8Rung (k + 1) = glue (e8Rung k) e8) ∧
    (∀ k p (hp : p.Prime), (rungStep (k + 1) p hp).L' = glue (rungStep k p hp).L' e8) ∧
    (∀ k (S : Shtuka (k + 1)), (ofGenus S.G).IsEigen (fun _ => 1) (fun p => (photonCount (8 * (k + 1)) p : ℚ)) ∧
      HasGaloisRep (ofGenus S.G).rank (fun p => (photonCount (8 * (k + 1)) p : ℚ))) :=
  ⟨e8Layer_member, fun G => G.member_zero, fun G => G.gaussMember_eq,
    fun k p hp => ⟨rungInf_legs k p hp, (rungInf_down_up k p hp).1, (rungInf_down_up k p hp).2,
      rungInf_balancedInf k p hp, rungInf_Lz k p hp, rungStep_L k p hp, (rungStep k p hp).inf_eq⟩,
    fun k => ⟨e8Rung_integral k, e8Rung_even k, rfl⟩, fun k p hp => (rungStep_succ k p hp).2.2,
    fun k S => ⟨(photon_every_rank k S).1, (photon_every_rank k S).2.1⟩⟩

end RH.GlobalShtuka
