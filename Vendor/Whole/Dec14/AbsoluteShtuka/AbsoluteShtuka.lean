import Mathlib
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec14.OggShtuka.OggFrobCD
import Vendor.Whole.Dec14.FreyStitch.Conductor
import Vendor.Whole.Dec14.AbcRow.AbcHeight
import Vendor.Whole.Dec14.CodeDescent.CodeDescent

/-!
# The absolute shtuka: a candidate definition over `ℚ`, assembled from the tree

A shtuka over a function field is a bundle `E` with a modification `E ⇢ τE` at its legs, `τE` the Frobenius twist; its
degree is preserved, and on the moduli the Hecke operators are Frobenius (Drinfeld–Lafforgue). No definition of an
absolute shtuka over `ℚ` has been published. This file builds a candidate from what the tree has, and puts the tree's
results on it as instances.

* **The bundle and its modification** (`LegModification`): lattices `L`, `L'` in a group `V` (a rational quadratic space
  in the instances: the form is the metric at `∞`, `L` the integral structure at each `p`), with `M = L ⊓ L'` of finite
  index in both and every prime of `[L : M]`, `[L' : M]` in a finite set `legs`. Off the legs `L` and `L'` agree:
  `L ⊗ ℤ_(p) = L' ⊗ ℤ_(p)` (`agree_off_legs`).
* **Degree and the product formula.** `log [L : M] = Σ_{p ∈ legs} v_p [L : M] log p` (`log_down`, `log_up`), so the
  change of degree `log [L' : M] − log [L : M]` is a sum of local terms over the legs (`degChange_eq_sum`). Balanced
  prime by prime is equal indices and a zero change (`balanced_iff`, `balanced_iff_degChange`). At `∞`, for real
  lattices, `log covol L₁ − log covol L₂` is the same sum of local terms (`log_covolume_sub`).
* **The moduli and the Frobenius equation** (`LegModuli`): classes and one-leg Hecke counts at each prime. The Frobenius
  equation in Drinfeld–Lafforgue form (`FrobeniusEquation`): every Hecke eigensystem is the Frobenius traces of a
  continuous `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`; for a glued genus it is `GlobalHolonomy` (`frobeniusEquation_ofGenus`).
  In Čerednik–Drinfeld form (`PointFrobeniusAt`): the one-leg modification at `p` is a shift, and Frobenius on the points
  is that shift.
* **`AbsShtuka`**: a modification with one leg, its degree balanced, a moduli in which `L'` is counted among the one-leg
  modifications of `L`, and the Frobenius equation.

Instances.
* **A, Kneser's neighbour** (`KneserData.kneser_shtuka`, general): `L` integral and even for a symmetric form `B`,
  `v ∈ L` with `B(v, v) ∈ 2p²ℤ`, `y ∈ L` with `B(y, v) = 1`; then `M = {x ∈ L : B(x, v) ∈ pℤ}` and `L' = M + ℤ v/p`
  have `L ⊓ L' = M`, `[L : M] = [L' : M] = p`, and `L'` is integral and even. At E8 (`e8Kneser`) the data exist at every
  prime: `v = (3, 1, …, 1)` at `2`, and at odd `p` a vector built from Lagrange's four squares for `(p² − 1)/4`.
* **B, the genus** (`ofGenus`, `legCount_shtuka`, `ofShtuka`, `e8Shtuka`): the moduli of a member of the shtuka family,
  each class with `photonCount (8k) p` one-leg modifications; with `GlobalHolonomy` and a class map it carries a Kneser
  step as an absolute shtuka. At rank 8 everything is proved: `e8Shtuka p`.
* **C, Čerednik–Drinfeld** (`cdModuli`, `cd_frobenius`): on a quaternion class set the one-leg modification at `p` is the
  adelic shift by `π`, and the geometric Frobenius of the supersingular places is that shift. Under the record's
  Čerednik–Drinfeld data the two matrix identities it needs are theorems (`cd_frobenius_of_cerednikDrinfeld`).
* **D, Frey** (`freyMod`, `frey_szpiro_legs`, `freyPackage_szpiro_legs`): the discriminant modification `Δℤ ⊆ ℤ` of the
  Frey curve of `A + B = C` has legs the primes of `ABC`; it is never balanced, and Szpiro bounds its change of degree by
  `(6 + ε) Σ_{legs} log p + log K`; the leg weight `Σ_{legs} log p` is Alpöge's logarithmic radical of `A/C`
  (`legWeight_eq_logarithmicRadical`).

The capstone is `absolute_shtuka`.
-/

set_option autoImplicit false

namespace RH.AbsoluteShtuka

/-! ## 1. The local degree and the product formula -/

/-- The local degree of a positive integer `N` at `p`: `v_p(N) · log p`. -/
noncomputable def localDeg (N p : ℕ) : ℝ := (N.factorization p : ℝ) * Real.log p

/-- `localDeg N p = 0` off the primes of `N`. -/
theorem localDeg_eq_zero {N p : ℕ} (hp : p ∉ N.primeFactors) : localDeg N p = 0 := by
  rw [localDeg, ← Nat.support_factorization, Finsupp.notMem_support_iff] at *
  rw [hp]
  simp

/-- **The product formula for an integer.** For every finite set `S` containing the primes of `N`,
`log N = Σ_{p ∈ S} v_p(N) log p`: the archimedean size of `N` is the sum of its local terms. -/
theorem log_eq_sum_localDeg {N : ℕ} {S : Finset ℕ} (hS : N.primeFactors ⊆ S) :
    Real.log N = ∑ p ∈ S, localDeg N p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subset hS fun p _ hp => localDeg_eq_zero hp

/-- At a prime, equal local degrees mean equal valuations. -/
theorem localDeg_eq_iff {N N' p : ℕ} (hp : p.Prime) :
    localDeg N p = localDeg N' p ↔ N.factorization p = N'.factorization p := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [localDeg, localDeg, mul_left_inj' hlog.ne', Nat.cast_inj]

/-! ## 2. A modification at the legs -/

/-- **A modification of lattices at the legs.** Two lattices `L`, `L'` in a group `V` (in the instances a rational
quadratic space, so `L` is an adelic lattice: the form is the metric at `∞`, `L` the integral structure at each `p`), and a
finite set of primes `legs`, with `M = L ⊓ L'` of finite index in both and every prime of the two indices a leg. On the
absolute shtuka it is the bundle with its modification `L ⊇ M ⊆ L'`; `L` and `L'` agree at every place off the legs
(`agree_off_legs`). -/
structure LegModification (V : Type*) [AddCommGroup V] where
  L : AddSubgroup V
  L' : AddSubgroup V
  legs : Finset ℕ
  legs_prime : ∀ p ∈ legs, p.Prime
  down_ne_zero : (L ⊓ L').relIndex L ≠ 0
  up_ne_zero : (L ⊓ L').relIndex L' ≠ 0
  down_legs : ((L ⊓ L').relIndex L).primeFactors ⊆ legs
  up_legs : ((L ⊓ L').relIndex L').primeFactors ⊆ legs

namespace LegModification

variable {V : Type*} [AddCommGroup V] (E : LegModification V)

/-- The index `[L : M]`, `M = L ⊓ L'`: the step down. -/
noncomputable def down : ℕ := (E.L ⊓ E.L').relIndex E.L

/-- The index `[L' : M]`: the step up. -/
noncomputable def up : ℕ := (E.L ⊓ E.L').relIndex E.L'

/-- The change of degree: down by `log [L : M]`, up by `log [L' : M]`. -/
noncomputable def degChange : ℝ := Real.log E.up - Real.log E.down

/-- The local change of degree at `p`: `v_p [L' : M] log p − v_p [L : M] log p`. -/
noncomputable def localChange (p : ℕ) : ℝ := localDeg E.up p - localDeg E.down p

/-- **The degree condition, prime by prime**: at every prime the local terms of the two steps balance. -/
def Balanced : Prop := ∀ p, localDeg E.down p = localDeg E.up p

/-- **The product formula for the step down**: `log [L : M] = Σ_{p ∈ legs} v_p [L : M] log p`. -/
theorem log_down : Real.log E.down = ∑ p ∈ E.legs, localDeg E.down p :=
  log_eq_sum_localDeg E.down_legs

/-- **The product formula for the step up**: `log [L' : M] = Σ_{p ∈ legs} v_p [L' : M] log p`. -/
theorem log_up : Real.log E.up = ∑ p ∈ E.legs, localDeg E.up p :=
  log_eq_sum_localDeg E.up_legs

/-- **The change of degree is a sum of local terms over the legs.** -/
theorem degChange_eq_sum : E.degChange = ∑ p ∈ E.legs, E.localChange p := by
  rw [degChange, log_up, log_down, ← Finset.sum_sub_distrib]
  rfl

/-- Off the legs both local terms vanish: the modification is invisible there. -/
theorem localDeg_off_legs {p : ℕ} (hp : p ∉ E.legs) : localDeg E.down p = 0 ∧ localDeg E.up p = 0 :=
  ⟨localDeg_eq_zero fun h => hp (E.down_legs h), localDeg_eq_zero fun h => hp (E.up_legs h)⟩

/-- **Balanced prime by prime is equal indices.** -/
theorem balanced_iff : E.Balanced ↔ E.down = E.up := by
  constructor
  · intro h
    refine Nat.eq_of_factorization_eq E.down_ne_zero E.up_ne_zero fun p => ?_
    by_cases hp : p.Prime
    · exact (localDeg_eq_iff hp).1 (h p)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h p
    rw [h]

/-- **Balanced prime by prime is a zero change of degree.** -/
theorem balanced_iff_degChange : E.Balanced ↔ E.degChange = 0 := by
  rw [balanced_iff, degChange, sub_eq_zero]
  have h1 : (0 : ℝ) < E.down := by exact_mod_cast Nat.pos_of_ne_zero E.down_ne_zero
  have h2 : (0 : ℝ) < E.up := by exact_mod_cast Nat.pos_of_ne_zero E.up_ne_zero
  constructor
  · intro h; rw [h]
  · intro h
    exact_mod_cast (Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) h.symm)

end LegModification

/-! ## 3. Agreement off the legs -/

section Local

variable {V : Type*} [AddCommGroup V]

/-- The lattice at the place `p`: the vectors `x` with `m • x ∈ L` for some `m` prime to `p` (`L ⊗ ℤ_(p)`). -/
def localize (L : AddSubgroup V) (p : ℕ) : Set V := {x | ∃ m : ℕ, ¬ p ∣ m ∧ m • x ∈ L}

theorem localize_mono {H K : AddSubgroup V} (h : H ≤ K) (p : ℕ) : localize H p ⊆ localize K p :=
  fun _ ⟨m, hm, hx⟩ => ⟨m, hm, h hx⟩

/-- A sublattice of finite index prime to `p` has the same lattice at `p`. -/
theorem localize_eq_of_relIndex {H K : AddSubgroup V} (h : H ≤ K) {p : ℕ} (hp : p.Prime)
    (hpi : ¬ p ∣ H.relIndex K) : localize H p = localize K p := by
  refine (localize_mono h p).antisymm fun x ⟨m, hm, hx⟩ => ⟨H.relIndex K * m, ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · exact hpi h1
    · exact hm h1
  · rw [mul_comm, mul_nsmul]
    exact AddSubgroup.nsmul_relIndex_mem H hx

/-- **The two lattices agree at every place off the legs**: `L ⊗ ℤ_(p) = L' ⊗ ℤ_(p)` for every prime `p` not a leg. -/
theorem LegModification.agree_off_legs (E : LegModification V) {p : ℕ} (hp : p.Prime) (hpl : p ∉ E.legs) :
    localize E.L p = localize E.L' p := by
  have hd : ¬ p ∣ E.down := fun h => hpl (E.down_legs (Nat.mem_primeFactors.2 ⟨hp, h, E.down_ne_zero⟩))
  have hu : ¬ p ∣ E.up := fun h => hpl (E.up_legs (Nat.mem_primeFactors.2 ⟨hp, h, E.up_ne_zero⟩))
  rw [← localize_eq_of_relIndex inf_le_left hp hd, ← localize_eq_of_relIndex inf_le_right hp hu]

end Local

/-! ## 4. The archimedean place: covolume -/

/-- **The product formula for real lattices.** For lattices `L₁ ≤ L₂` in `ℝ^ι`, the archimedean change of degree
`log covol L₁ − log covol L₂` is the sum, over the primes of the index, of the local terms `v_p [L₂ : L₁] log p`. On the
absolute shtuka it is the global degree balanced by the product formula, with the metric at `∞`. -/
theorem log_covolume_sub {ι : Type*} [Fintype ι] (L₁ L₂ : Submodule ℤ (ι → ℝ)) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    Real.log (ZLattice.covolume L₁) - Real.log (ZLattice.covolume L₂) =
      ∑ p ∈ (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup).primeFactors,
        localDeg (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup) p := by
  rw [← log_eq_sum_localDeg subset_rfl, ← ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ h]
  exact (Real.log_div (ZLattice.covolume_pos L₁).ne' (ZLattice.covolume_pos L₂).ne').symm

/-! ## 5. Instance A: Kneser's neighbour, one leg at `p` -/

/-- An additive map to `ℚ` with integer values, read as a map to `ℤ`. -/
noncomputable def liftInt {G : Type*} [AddGroup G] (f : G →+ ℚ) (hf : ∀ g, ∃ z : ℤ, f g = z) : G →+ ℤ where
  toFun g := (hf g).choose
  map_zero' := by
    have h : (((hf 0).choose : ℤ) : ℚ) = 0 := by rw [← (hf 0).choose_spec, map_zero]
    exact_mod_cast h
  map_add' a b := by
    have h : (((hf (a + b)).choose : ℤ) : ℚ) = (hf a).choose + (hf b).choose := by
      rw [← (hf (a + b)).choose_spec, ← (hf a).choose_spec, ← (hf b).choose_spec, map_add]
    exact_mod_cast h

theorem liftInt_spec {G : Type*} [AddGroup G] (f : G →+ ℚ) (hf : ∀ g, ∃ z : ℤ, f g = z) (g : G) :
    ((liftInt f hf g : ℤ) : ℚ) = f g :=
  (hf g).choose_spec.symm

/-- A surjective map to `ℤ` whose kernel-mod-`p` is `H` makes `H` of index `p`. -/
theorem index_eq_of_comap {G : Type*} [AddGroup G] {H : AddSubgroup G} (ψ : G →+ ℤ) (hψ : Function.Surjective ψ)
    (p : ℕ) (hH : H = (AddSubgroup.zmultiples (p : ℤ)).comap ψ) : H.index = p := by
  rw [hH, AddSubgroup.index_comap_of_surjective _ hψ, Int.index_zmultiples, Int.natAbs_natCast]

section Kneser

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)

/-- `B` takes integer values on `L`. -/
def IsIntegral (L : AddSubgroup V) : Prop := ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, B x y = z

/-- `B(x, x)` is an even integer on `L`. -/
def IsEven (L : AddSubgroup V) : Prop := ∀ x ∈ L, ∃ z : ℤ, B x x = 2 * z

/-- Kneser's `M = {x ∈ L : B(x, v) ∈ pℤ}`. -/
def kneserM (L : AddSubgroup V) (p : ℕ) (v : V) : AddSubgroup V where
  carrier := {x | x ∈ L ∧ ∃ z : ℤ, B x v = p * z}
  add_mem' := by
    rintro x x' ⟨hx, z, hz⟩ ⟨hx', z', hz'⟩
    refine ⟨L.add_mem hx hx', z + z', ?_⟩
    simp only [map_add, LinearMap.add_apply, hz, hz']
    push_cast
    ring
  zero_mem' := ⟨L.zero_mem, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨hx, z, hz⟩
    refine ⟨L.neg_mem hx, -z, ?_⟩
    simp only [map_neg, LinearMap.neg_apply, hz]
    push_cast
    ring

/-- Kneser's neighbour `L' = M + ℤ · (v / p)`. -/
def kneserL' (L : AddSubgroup V) (p : ℕ) (v : V) : AddSubgroup V :=
  kneserM B L p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v)

/-- **The data of a Kneser step at `p`.** An integral even lattice `L` for a symmetric form `B`, a vector `v ∈ L` with
`B(v, v) ∈ 2p²ℤ`, and `y ∈ L` with `B(y, v) = 1` (for unimodular `L`, `v` primitive gives such a `y`). -/
structure KneserData where
  L : AddSubgroup V
  p : ℕ
  hp : p.Prime
  v : V
  y : V
  hv : v ∈ L
  hy : y ∈ L
  hyv : B y v = 1
  hvv : ∃ z : ℤ, B v v = 2 * p ^ 2 * z
  symm : ∀ x x', B x x' = B x' x
  integral : IsIntegral B L
  even : IsEven B L

namespace KneserData

variable {B} (K : KneserData B)

/-- `M = {x ∈ L : B(x, v) ∈ pℤ}`. -/
def M : AddSubgroup V := kneserM B K.L K.p K.v

/-- `L' = M + ℤ · (v / p)`. -/
def L' : AddSubgroup V := kneserL' B K.L K.p K.v

/-- `w = v / p`. -/
noncomputable def w : V := (K.p : ℚ)⁻¹ • K.v

theorem p_ne_zero : (K.p : ℚ) ≠ 0 := by exact_mod_cast K.hp.ne_zero

theorem B_w_left (x : V) : B K.w x = (K.p : ℚ)⁻¹ * B K.v x := by
  simp [w, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem B_w_right (x : V) : B x K.w = (K.p : ℚ)⁻¹ * B x K.v := by
  simp [w, map_smul, smul_eq_mul]

theorem v_mem_M : K.v ∈ K.M := by
  obtain ⟨z, hz⟩ := K.hvv
  refine ⟨K.hv, 2 * K.p * z, ?_⟩
  rw [hz]
  push_cast
  ring

theorem M_le_L : K.M ≤ K.L := fun _ hx => hx.1

theorem M_le_L' : K.M ≤ K.L' := le_sup_left

theorem w_mem_L' : K.w ∈ K.L' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)

theorem mem_L'_iff {x : V} : x ∈ K.L' ↔ ∃ m ∈ K.M, ∃ k : ℤ, m + k • K.w = x := by
  constructor
  · intro hx
    obtain ⟨m, hm, u, hu, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hu
    exact ⟨m, hm, k, rfl⟩
  · rintro ⟨m, hm, k, rfl⟩
    exact K.L'.add_mem (K.M_le_L' hm) (AddSubgroup.zsmul_mem _ K.w_mem_L' k)

theorem B_v_y : B K.v K.y = 1 := by rw [K.symm, K.hyv]

/-- `B(m + k w, y) = B(m, y) + k / p`. -/
theorem B_comb_y (m : V) (k : ℤ) : B (m + k • K.w) K.y = B m K.y + k * (K.p : ℚ)⁻¹ := by
  rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, K.B_w_left, K.B_v_y, zsmul_eq_mul]
  ring

/-- `k • w = j • v` when `k = p j`. -/
theorem zsmul_w (j : ℤ) : (K.p * j : ℤ) • K.w = j • K.v := by
  rw [w, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  congr 1
  push_cast
  field_simp [K.p_ne_zero]

/-- A vector of `L'` with `B(x, y)` an integer lies in `M`. -/
theorem mem_M_of_int {x : V} (hx : x ∈ K.L') (hint : ∃ j : ℤ, B x K.y = j) : x ∈ K.M := by
  obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.1 hx
  obtain ⟨j, hj⟩ := hint
  obtain ⟨z₁, hz₁⟩ := K.integral m (K.M_le_L hm) K.y K.hy
  rw [K.B_comb_y, hz₁] at hj
  have hk : k = K.p * (j - z₁) := by
    have hk' : (k : ℚ) * (K.p : ℚ)⁻¹ = j - z₁ := by linarith
    have : (k : ℚ) = K.p * (j - z₁) := by rw [← hk']; field_simp [K.p_ne_zero]
    exact_mod_cast this
  rw [hk, K.zsmul_w]
  exact K.M.add_mem hm (AddSubgroup.zsmul_mem _ K.v_mem_M _)

/-- **`L ⊓ L' = M`.** -/
theorem inf_eq : K.L ⊓ K.L' = K.M := by
  refine le_antisymm (fun x hx => K.mem_M_of_int hx.2 (K.integral x hx.1 K.y K.hy)) (le_inf K.M_le_L K.M_le_L')

/-- `B(x, v)` on `L`, as an integer. -/
noncomputable def psiDown : K.L →+ ℤ :=
  liftInt ((B.flip K.v).toAddMonoidHom.comp K.L.subtype) fun x => K.integral x x.2 K.v K.hv

theorem psiDown_spec (x : K.L) : ((K.psiDown x : ℤ) : ℚ) = B x K.v :=
  liftInt_spec _ _ x

theorem psiDown_surjective : Function.Surjective K.psiDown := by
  intro n
  refine ⟨n • ⟨K.y, K.hy⟩, ?_⟩
  rw [map_zsmul]
  have : K.psiDown ⟨K.y, K.hy⟩ = 1 := by
    have h := K.psiDown_spec ⟨K.y, K.hy⟩
    rw [K.hyv] at h
    exact_mod_cast h
  rw [this, smul_eq_mul, mul_one]

/-- **`[L : M] = p`.** -/
theorem relIndex_down : K.M.relIndex K.L = K.p := by
  refine index_eq_of_comap K.psiDown K.psiDown_surjective K.p ?_
  ext x
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨-, z, hz⟩
    refine ⟨z, ?_⟩
    have h := K.psiDown_spec x
    rw [hz] at h
    have : (K.psiDown x : ℚ) = (z * K.p : ℤ) := by rw [h]; push_cast; ring
    rw [smul_eq_mul]
    exact_mod_cast this.symm
  · rintro ⟨z, hz⟩
    refine ⟨x.2, z, ?_⟩
    rw [← K.psiDown_spec x, ← hz, smul_eq_mul]
    push_cast
    ring

/-- `p · B(x, y)` on `L'`, an integer. -/
theorem int_up (x : K.L') : ∃ z : ℤ, (AddMonoidHom.mulLeft (K.p : ℚ)).comp
    ((B.flip K.y).toAddMonoidHom.comp K.L'.subtype) x = z := by
  obtain ⟨m, hm, k, hx⟩ := K.mem_L'_iff.1 x.2
  obtain ⟨z₁, hz₁⟩ := K.integral m (K.M_le_L hm) K.y K.hy
  refine ⟨K.p * z₁ + k, ?_⟩
  show (K.p : ℚ) * B (x : V) K.y = _
  rw [← hx, K.B_comb_y, hz₁]
  push_cast
  field_simp [K.p_ne_zero]

/-- `p · B(x, y)` on `L'`, as an integer. -/
noncomputable def psiUp : K.L' →+ ℤ :=
  liftInt ((AddMonoidHom.mulLeft (K.p : ℚ)).comp ((B.flip K.y).toAddMonoidHom.comp K.L'.subtype)) K.int_up

theorem psiUp_spec (x : K.L') : ((K.psiUp x : ℤ) : ℚ) = K.p * B x K.y :=
  liftInt_spec _ _ x

theorem psiUp_surjective : Function.Surjective K.psiUp := by
  intro n
  refine ⟨n • ⟨K.w, K.w_mem_L'⟩, ?_⟩
  rw [map_zsmul]
  have : K.psiUp ⟨K.w, K.w_mem_L'⟩ = 1 := by
    have h := K.psiUp_spec ⟨K.w, K.w_mem_L'⟩
    simp only at h
    rw [K.B_w_left, K.B_v_y, mul_one, mul_inv_cancel₀ K.p_ne_zero] at h
    exact_mod_cast h
  rw [this, smul_eq_mul, mul_one]

/-- **`[L' : M] = p`.** -/
theorem relIndex_up : K.M.relIndex K.L' = K.p := by
  refine index_eq_of_comap K.psiUp K.psiUp_surjective K.p ?_
  ext x
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := K.integral x (K.M_le_L hx) K.y K.hy
    refine ⟨z, ?_⟩
    have h := K.psiUp_spec x
    rw [hz] at h
    rw [smul_eq_mul]
    have : ((z * K.p : ℤ) : ℚ) = K.psiUp x := by rw [h]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨z, hz⟩
    refine K.mem_M_of_int x.2 ⟨z, ?_⟩
    have h := K.psiUp_spec x
    rw [← hz, smul_eq_mul] at h
    push_cast at h
    have h2 : (K.p : ℚ) * (B x K.y - z) = 0 := by rw [mul_sub]; linarith
    have := (mul_eq_zero.1 h2).resolve_left K.p_ne_zero
    linarith

/-- **`L'` is integral.** -/
theorem integral_L' : IsIntegral B K.L' := by
  intro x hx x' hx'
  obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.1 hx
  obtain ⟨m', hm', k', rfl⟩ := K.mem_L'_iff.1 hx'
  obtain ⟨a, ha⟩ := K.integral m (K.M_le_L hm) m' (K.M_le_L hm')
  obtain ⟨b, hb⟩ := hm.2
  obtain ⟨c, hc⟩ := hm'.2
  obtain ⟨d, hd⟩ := K.hvv
  refine ⟨a + k' * b + k * c + k * k' * (2 * d), ?_⟩
  have e1 : B K.w m' = (K.p : ℚ)⁻¹ * B m' K.v := by rw [K.B_w_left, K.symm]
  have e2 : B K.w K.w = (K.p : ℚ)⁻¹ * ((K.p : ℚ)⁻¹ * B K.v K.v) := by rw [K.B_w_left, K.B_w_right]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
  rw [ha, K.B_w_right, hb, e1, hc, e2, hd]
  push_cast
  field_simp [K.p_ne_zero]
  ring

/-- **`L'` is even.** -/
theorem even_L' : IsEven B K.L' := by
  intro x hx
  obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.1 hx
  obtain ⟨a, ha⟩ := K.even m (K.M_le_L hm)
  obtain ⟨b, hb⟩ := hm.2
  obtain ⟨d, hd⟩ := K.hvv
  refine ⟨a + k * b + k * k * d, ?_⟩
  have e1 : B K.w m = (K.p : ℚ)⁻¹ * B m K.v := by rw [K.B_w_left, K.symm]
  have e2 : B K.w K.w = (K.p : ℚ)⁻¹ * ((K.p : ℚ)⁻¹ * B K.v K.v) := by rw [K.B_w_left, K.B_w_right]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
  rw [ha, K.B_w_right, e1, hb, e2, hd]
  push_cast
  field_simp [K.p_ne_zero]
  ring

theorem down_eq : (K.L ⊓ K.L').relIndex K.L = K.p := by rw [K.inf_eq, K.relIndex_down]

theorem up_eq : (K.L ⊓ K.L').relIndex K.L' = K.p := by rw [K.inf_eq, K.relIndex_up]

/-- **Kneser's step as a modification with one leg at `p`.** -/
def toLegModification : LegModification V where
  L := K.L
  L' := K.L'
  legs := {K.p}
  legs_prime q hq := by rw [Finset.mem_singleton.1 hq]; exact K.hp
  down_ne_zero := by rw [K.down_eq]; exact K.hp.ne_zero
  up_ne_zero := by rw [K.up_eq]; exact K.hp.ne_zero
  down_legs := by rw [K.down_eq, K.hp.primeFactors]
  up_legs := by rw [K.up_eq, K.hp.primeFactors]

/-- **Instance A.** Kneser's step at `p` is a modification with the single leg `p`, both indices `p`, the degree balanced
prime by prime and in total, and the neighbour `L'` again integral and even. -/
theorem kneser_shtuka :
    K.toLegModification.legs = {K.p} ∧ K.toLegModification.down = K.p ∧ K.toLegModification.up = K.p ∧
      K.toLegModification.Balanced ∧ K.toLegModification.degChange = 0 ∧
      K.L ⊓ K.L' = K.M ∧ IsIntegral B K.L' ∧ IsEven B K.L' := by
  have hb : K.toLegModification.Balanced := by
    rw [LegModification.balanced_iff]
    exact K.down_eq.trans K.up_eq.symm
  exact ⟨rfl, K.down_eq, K.up_eq, hb, (LegModification.balanced_iff_degChange _).1 hb, K.inf_eq,
    K.integral_L', K.even_L'⟩

end KneserData

end Kneser

/-! ## 6. Instance A at E8, at every prime -/

section E8

open RH.CodeDescent RH.OpenAIERH.Tensor

/-- Half the dot product, `B(x, y) = ½ x · y`, on `ℚⁿ`. -/
def halfDot (n : ℕ) : LinearMap.BilinForm ℚ (Fin n → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x ⬝ᵥ y) / 2)
    (fun x x' y => by rw [add_dotProduct, add_div])
    (fun c x y => by rw [smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_div_assoc])
    (fun x y y' => by rw [dotProduct_add, add_div])
    (fun c x y => by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_div_assoc])

theorem halfDot_apply (n : ℕ) (x y : Fin n → ℚ) : halfDot n x y = (x ⬝ᵥ y) / 2 := rfl

theorem halfDot_symm (n : ℕ) (x y : Fin n → ℚ) : halfDot n x y = halfDot n y x := by
  rw [halfDot_apply, halfDot_apply, dotProduct_comm]

/-- `ℤⁿ → ℚⁿ`. -/
def castVec (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℚ) := AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)

theorem castVec_dot (n : ℕ) (a b : Fin n → ℤ) : castVec n a ⬝ᵥ castVec n b = ((a ⬝ᵥ b : ℤ) : ℚ) := by
  simp [dotProduct, castVec]

theorem halfDot_castVec (n : ℕ) (a b : Fin n → ℤ) :
    halfDot n (castVec n a) (castVec n b) = ((a ⬝ᵥ b : ℤ) : ℚ) / 2 := by
  rw [halfDot_apply, castVec_dot]

/-- **E8 in `ℚ⁸`**: the tree's `cA`, Construction A of `RM(1, 3)` (`RH.CodeDescent.lam_three`: `Λ₃ = cA`; with `½ x · y`
it is isometric to the `E8` Cartan form, `RH.OpenAIERH.Tensor.constructionA_e8`). -/
def e8 : AddSubgroup (Fin 8 → ℚ) := cA.map (castVec 8)

theorem cA_even : (∀ y ∈ cA, ∀ y' ∈ cA, (2 : ℤ) ∣ y ⬝ᵥ y') ∧ ∀ y ∈ cA, (4 : ℤ) ∣ y ⬝ᵥ y := by
  have h := lam_even 3 le_rfl
  rw [lam_three] at h
  exact h

theorem e8_integral : IsIntegral (halfDot 8) e8 := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨z, hz⟩ := cA_even.1 a ha b hb
  exact ⟨z, by rw [halfDot_castVec, hz]; push_cast; ring⟩

theorem e8_even : IsEven (halfDot 8) e8 := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, hz⟩ := cA_even.2 a ha
  exact ⟨z, by rw [halfDot_castVec, hz]; push_cast; ring⟩

theorem two_smul_mem_cA (u : Fin 8 → ℤ) : (2 : ℤ) • u ∈ cA := by
  rw [← lam_three, mem_lam_iff]
  refine ⟨0, ?_⟩
  funext i
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [redN, h2]

theorem ones_mem_cA : (fun _ => (1 : ℤ)) ∈ cA := by
  rw [← lam_three, mem_lam_iff]
  exact ⟨![1, 0, 0, 0], by decide +kernel⟩

/-- Four squares for `n`, as a vector. -/
theorem exists_fourSq (n : ℕ) : ∃ f : Fin 4 → ℕ, f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 = n := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨![a, b, c, d], by simpa using h⟩

/-- A choice of four squares summing to `n` (Lagrange). -/
noncomputable def fourSq (n : ℕ) : Fin 4 → ℕ := (exists_fourSq n).choose

theorem fourSq_spec (n : ℕ) : fourSq n 0 ^ 2 + fourSq n 1 ^ 2 + fourSq n 2 ^ 2 + fourSq n 3 ^ 2 = n :=
  (exists_fourSq n).choose_spec

/-- For odd `p = 2k + 1`: `f = fourSq (k² + k)`, so `1 + 4 Σ fᵢ² = p²`. -/
noncomputable def oddSq (p : ℕ) : Fin 4 → ℤ := fun i => (fourSq ((p / 2) ^ 2 + p / 2) i : ℤ)

/-- The vector `v` at `p`: `(3, 1, 1, 1, 1, 1, 1, 1)` at `p = 2`; `2 (1, 2f₀, 2f₁, 2f₂, 2f₃, 0, 0, 0)` at odd `p`. -/
noncomputable def e8V (p : ℕ) : Fin 8 → ℤ :=
  if p = 2 then ![3, 1, 1, 1, 1, 1, 1, 1]
  else ![2, 4 * oddSq p 0, 4 * oddSq p 1, 4 * oddSq p 2, 4 * oddSq p 3, 0, 0, 0]

/-- The vector `y` at `p`, with `½ y · v = 1`: `(0, 2, 0, …)` at `p = 2`; `(1 − 2Σfᵢ, 1, …, 1)` at odd `p`. -/
noncomputable def e8Y (p : ℕ) : Fin 8 → ℤ :=
  if p = 2 then ![0, 2, 0, 0, 0, 0, 0, 0]
  else ![1 - 2 * (oddSq p 0 + oddSq p 1 + oddSq p 2 + oddSq p 3), 1, 1, 1, 1, 1, 1, 1]

theorem e8V_mem (p : ℕ) : e8V p ∈ cA := by
  unfold e8V
  split_ifs
  · have : (![3, 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ℤ) = (fun _ => 1) + (2 : ℤ) • ![1, 0, 0, 0, 0, 0, 0, 0] := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact cA.add_mem ones_mem_cA (two_smul_mem_cA _)
  · have : (![2, 4 * oddSq p 0, 4 * oddSq p 1, 4 * oddSq p 2, 4 * oddSq p 3, 0, 0, 0] : Fin 8 → ℤ) =
        (2 : ℤ) • ![1, 2 * oddSq p 0, 2 * oddSq p 1, 2 * oddSq p 2, 2 * oddSq p 3, 0, 0, 0] := by
      funext i; fin_cases i <;> simp <;> ring
    rw [this]
    exact two_smul_mem_cA _

theorem e8Y_mem (p : ℕ) : e8Y p ∈ cA := by
  unfold e8Y
  split_ifs
  · have : (![0, 2, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) = (2 : ℤ) • ![0, 1, 0, 0, 0, 0, 0, 0] := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact two_smul_mem_cA _
  · have : (![1 - 2 * (oddSq p 0 + oddSq p 1 + oddSq p 2 + oddSq p 3), 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ℤ) =
        (fun _ => 1) + (2 : ℤ) • ![-(oddSq p 0 + oddSq p 1 + oddSq p 2 + oddSq p 3), 0, 0, 0, 0, 0, 0, 0] := by
      funext i; fin_cases i <;> simp; ring
    rw [this]
    exact cA.add_mem ones_mem_cA (two_smul_mem_cA _)

theorem e8_yv (p : ℕ) : e8Y p ⬝ᵥ e8V p = 2 := by
  unfold e8Y e8V
  split_ifs
  · decide
  · simp [dotProduct, Fin.sum_univ_eight]
    ring

theorem e8_vv (p : ℕ) (hp : p.Prime) : e8V p ⬝ᵥ e8V p = 4 * p ^ 2 := by
  unfold e8V
  split_ifs with h
  · subst h; decide
  · have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left h
    have hpk : (p : ℤ) = 2 * (p / 2 : ℕ) + 1 := by
      have := Nat.div_add_mod p 2
      rw [hodd] at this
      exact_mod_cast this.symm
    have hsq : (oddSq p 0) ^ 2 + (oddSq p 1) ^ 2 + (oddSq p 2) ^ 2 + (oddSq p 3) ^ 2 =
        ((p / 2 : ℕ) : ℤ) ^ 2 + (p / 2 : ℕ) := by
      simp only [oddSq]
      exact_mod_cast fourSq_spec ((p / 2) ^ 2 + p / 2)
    simp [dotProduct, Fin.sum_univ_eight]
    rw [hpk]
    linear_combination 16 * hsq

/-- **E8's Kneser step at `p`**, for every prime `p`. -/
noncomputable def e8Kneser (p : ℕ) (hp : p.Prime) : KneserData (halfDot 8) where
  L := e8
  p := p
  hp := hp
  v := castVec 8 (e8V p)
  y := castVec 8 (e8Y p)
  hv := ⟨e8V p, e8V_mem p, rfl⟩
  hy := ⟨e8Y p, e8Y_mem p, rfl⟩
  hyv := by rw [halfDot_castVec, e8_yv]; norm_num
  hvv := ⟨1, by rw [halfDot_castVec, e8_vv p hp]; push_cast; ring⟩
  symm := halfDot_symm 8
  integral := e8_integral
  even := e8_even

end E8

/-! ## 7. The moduli and the Frobenius equation -/

/-- **The moduli of the bundle, at the level of classes.** A finite set of classes `X`, the rank, and at each prime `p`
the number `hecke p i j` of one-leg modifications at `p` of a lattice of class `i` that land in class `j`. -/
structure LegModuli where
  X : Type
  [instFintype : Fintype X]
  [instDecEq : DecidableEq X]
  rank : ℕ
  hecke : ℕ → X → X → ℕ

attribute [instance] LegModuli.instFintype LegModuli.instDecEq

namespace LegModuli

variable (M : LegModuli)

/-- The one-leg Hecke operator at `p` on functions on the classes. -/
def heckeOp (p : ℕ) : Matrix M.X M.X ℚ := Matrix.of fun i j => (M.hecke p i j : ℚ)

/-- `f` is a common eigenvector of the one-leg Hecke operators, with eigenvalue `a p` at `p`. -/
def IsEigen (f : M.X → ℚ) (a : ℕ → ℚ) : Prop := f ≠ 0 ∧ ∀ p, p.Prime → (M.heckeOp p).mulVec f = a p • f

/-- **The Frobenius equation, Drinfeld–Lafforgue form.** Every eigensystem of the one-leg Hecke operators is the system
of Frobenius traces of a continuous `ℓ`-adic representation of `Gal(ℚ̄/ℚ)` of the rank (`RH.GluedGenus.HasGaloisRep`:
Mathlib's arithmetic Frobenius elements, the real Galois group). -/
def FrobeniusEquation : Prop := ∀ f a, M.IsEigen f a → RH.GluedGenus.HasGaloisRep M.rank a

/-- The number of one-leg modifications at `p` of a lattice of class `i`. -/
def legCount (p : ℕ) (i : M.X) : ℕ := ∑ j, M.hecke p i j

/-- **The Frobenius equation at a leg, pointwise (Čerednik–Drinfeld form).** Through an injection `pt` of the classes into
a set of points, the one-leg modification at `p` is a single class `τ i` (`hecke p i j = [τ i = j]`), and the map `Φ`
of the points sends `pt c` to `pt (τ c)`. As a predicate on abstract `Φ` it is weak; its content is the instance, where
`Φ` is the geometric Frobenius of the supersingular places (`cd_frobenius`). -/
def PointFrobeniusAt (p : ℕ) {Q : Type*} (Φ : Q → Q) (pt : M.X → Q) : Prop :=
  Function.Injective pt ∧
    ∃ τ : M.X → M.X, (∀ i j, M.hecke p i j = if τ i = j then 1 else 0) ∧ ∀ c, Φ (pt c) = pt (τ c)

end LegModuli

/-- The moduli of a glued genus: its classes, rank and Kneser neighbour counts. -/
def ofGenus (G : RH.GluedGenus) : LegModuli where
  X := G.ι
  rank := G.rank
  hecke := G.nbr

/-- **For a genus, the Frobenius equation is `GlobalHolonomy`.** -/
theorem frobeniusEquation_ofGenus (G : RH.GluedGenus) :
    (ofGenus G).FrobeniusEquation ↔ RH.GluedGenus.GlobalHolonomy G :=
  Iff.rfl

/-- **The row count of a shtuka member is the photon count**: every class of `S` has `photonCount (8k) p` one-leg
modifications at `p`. -/
theorem legCount_shtuka {k : ℕ} (S : RH.ShtukaFamily.Shtuka k) {p : ℕ} (hp : p.Prime) (i : S.G.ι) :
    (ofGenus S.G).legCount p i = RH.ShtukaFamily.photonCount (8 * k) p :=
  S.kneser p hp i

/-! ## 8. The absolute shtuka -/

/-- **A candidate absolute shtuka over `ℚ`, with one leg.** A modification `L ⊇ M ⊆ L'` whose indices are supported at
the single leg `leg` and equal (the degree balanced prime by prime, `AbsShtuka.balanced_legs`), a moduli of classes
in which `L'` is counted among the one-leg modifications of `L` at the leg, and the Frobenius equation on the moduli. -/
structure AbsShtuka (V : Type*) [AddCommGroup V] extends LegModification V where
  leg : ℕ
  legs_eq : legs = {leg}
  balanced : (L ⊓ L').relIndex L = (L ⊓ L').relIndex L'
  moduli : LegModuli
  cls : AddSubgroup V → moduli.X
  counted : 0 < moduli.hecke leg (cls L) (cls L')
  frobenius : moduli.FrobeniusEquation

/-- The degree of an absolute shtuka is balanced prime by prime, and its change is zero. -/
theorem AbsShtuka.balanced_legs {V : Type*} [AddCommGroup V] (S : AbsShtuka V) :
    S.toLegModification.Balanced ∧ S.toLegModification.degChange = 0 := by
  have h : S.toLegModification.Balanced := (LegModification.balanced_iff _).2 S.balanced
  exact ⟨h, (LegModification.balanced_iff_degChange _).1 h⟩

/-- **Instance B.** A Kneser step `K` at `p`, a member `S` of the shtuka family, a class map in which `K.L'` is a counted
`p`-neighbour of `K.L`, and the member's `GlobalHolonomy`: an absolute shtuka with moduli the genus of `S`. -/
noncomputable def ofShtuka {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}
    (K : KneserData B) {k : ℕ} (S : RH.ShtukaFamily.Shtuka k) (cls : AddSubgroup V → S.G.ι)
    (hcls : 0 < S.G.nbr K.p (cls K.L) (cls K.L')) (hG : RH.GluedGenus.GlobalHolonomy S.G) : AbsShtuka V where
  toLegModification := K.toLegModification
  leg := K.p
  legs_eq := rfl
  balanced := K.down_eq.trans K.up_eq.symm
  moduli := ofGenus S.G
  cls := cls
  counted := hcls
  frobenius := hG

theorem e8Neighbours_pos (p : ℕ) : 0 < RH.GluedGenus.e8Neighbours p := by
  unfold RH.GluedGenus.e8Neighbours
  rw [Finset.sum_range_succ']
  simp

/-- **E8 at `p`, an absolute shtuka with no hypothesis.** Kneser's step of E8 at `p` (instance A), the genus of rank 8
(one class, `e8Neighbours p` neighbours) as the moduli, and its Frobenius equation `globalHolonomy_rank8`. -/
noncomputable def e8Shtuka (p : ℕ) (hp : p.Prime) : AbsShtuka (Fin 8 → ℚ) where
  toLegModification := (e8Kneser p hp).toLegModification
  leg := p
  legs_eq := rfl
  balanced := (e8Kneser p hp).down_eq.trans (e8Kneser p hp).up_eq.symm
  moduli := ofGenus RH.GluedGenus.rank8
  cls _ := (0 : Fin 1)
  counted := e8Neighbours_pos p
  frobenius := RH.GluedGenus.globalHolonomy_rank8

/-- `e8Shtuka` is `ofShtuka` on the family's member `k = 1`. -/
theorem e8Shtuka_eq_ofShtuka (p : ℕ) (hp : p.Prime) :
    e8Shtuka p hp = ofShtuka (e8Kneser p hp) RH.ShtukaFamily.shtukaOne (fun _ => (0 : Fin 1))
      (e8Neighbours_pos p) RH.GluedGenus.globalHolonomy_rank8 :=
  rfl

/-! ## 9. Instance C: the quaternion class set, Čerednik–Drinfeld -/

section CD

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld ModularCurve

variable {a b : ℚ}

/-- **The moduli of a quaternion class set.** The class set `ClassSet U` of `ℍ[ℚ, a, b]` over the finite adeles, with the
FLT tree's class-set Hecke matrices of the Hecke sets `T ℓ` (transposed, so row `i` counts the modifications of `i`),
finite through a matching `e` with a finite set. The rank `2` is that of the Galois representations of its eigenforms
(Eichler–Shimura, not wired here); the pointwise Frobenius equation does not use it. -/
noncomputable def cdModuli (U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (T : ℕ → Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) {P : Type*} [Fintype P] (e : ClassSet U ≃ P) :
    LegModuli where
  X := ClassSet U
  instFintype := Fintype.ofEquiv P e.symm
  instDecEq := Classical.decEq _
  rank := 2
  hecke ℓ i j := (classSetHeckeMatrix U (T ℓ) j i).toNat

open Classical in
/-- **Instance C: Čerednik–Drinfeld is the Frobenius equation at the leg `p`, as an adelic shift.** If the Frobenius
matrix of the supersingular places of level `N` in characteristic `p`, read through the matching `e`, is the class-set
Hecke matrix at `p`, and that matrix is the permutation matrix of the shift by `π`, then on the class-set moduli the
one-leg modification at `p` is the shift `c ↦ c · π`, and the geometric Frobenius of the supersingular places sends the
place of `c` to the place of `c · π` (`RH.OggShtuka.frob_eq_shift_of_matrix`). -/
theorem cd_frobenius {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K] {N : ℕ} [NeZero N]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {T : ℕ → Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} [Fintype ↥(ssPlaces p N K)]
    (e : ClassSet U ≃ ↥(ssPlaces p N K))
    (hCD : ∀ i j, ssFrobMatrixC p K N data hKr (e i) (e j) = classSetHeckeMatrix U (T p) i j)
    (hT : classSetHeckeMatrix U (T p) =
      Matrix.of (fun i j : ClassSet U => if classSetShift U π j = i then (1 : ℤ) else 0)) :
    (cdModuli U T e).PointFrobeniusAt p (frobOnPlacesGeomLevel K N data hKr) (fun c => (e c).1) ∧
      ∀ i j, (cdModuli U T e).hecke p i j = if classSetShift U π i = j then 1 else 0 := by
  have hh : ∀ i j, (cdModuli U T e).hecke p i j = if classSetShift U π i = j then 1 else 0 := by
    intro i j
    show (classSetHeckeMatrix U (T p) j i).toNat = _
    rw [hT]
    show (if classSetShift U π i = j then (1 : ℤ) else 0).toNat = _
    split_ifs <;> rfl
  exact ⟨⟨Subtype.val_injective.comp e.injective, classSetShift U π, hh,
    fun c => RH.OggShtuka.frob_eq_shift_of_matrix data hKr e hCD hT c⟩, hh⟩

end CD

/-! ## 10. Instance D: the Frey curve, Szpiro at the legs -/

section Frey

open OAI.NumberTheory.ABC

/-- In `A + B = C`, `2 ∣ ABC`. -/
theorem two_dvd_abc {A B C : ℕ} (h : A + B = C) : 2 ∣ A * B * C := by
  rcases Nat.even_or_odd A with hA | hA
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hA.two_dvd _) _
  rcases Nat.even_or_odd B with hB | hB
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hB.two_dvd _) _
  · have : Even C := h ▸ Odd.add_odd hA hB
    exact Dvd.dvd.mul_left this.two_dvd _

theorem abc_ne_zero {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C) : A * B * C ≠ 0 := by
  have hC : 0 < C := by omega
  positivity

/-- `16 (ABC)²` has exactly the primes of `ABC`. -/
theorem primeFactors_disc {A B C : ℕ} (h : A + B = C) (h0 : A * B * C ≠ 0) :
    (16 * (A * B * C) ^ 2).primeFactors = (A * B * C).primeFactors := by
  rw [Nat.primeFactors_mul (by norm_num) (pow_ne_zero _ h0), Nat.primeFactors_pow _ (by norm_num),
    show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  exact Finset.union_eq_right.2
    (Finset.singleton_subset_iff.2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, two_dvd_abc h, h0⟩))

/-- **The discriminant modification of the Frey curve of `A + B = C`.** In the rank-one lattice `ℤ`: `L = Δℤ`,
`Δ = 16 (ABC)²` (`RH.FreyStitch.freyAB_Δ`), and `L' = ℤ`; the legs are the primes of `ABC`. On the absolute shtuka it is
the abc side: a modification whose degree is not balanced (`freyMod_not_balanced`) but bounded at the legs
(`frey_szpiro_legs`). -/
noncomputable def freyMod (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A + B = C) : LegModification ℤ where
  L := AddSubgroup.zmultiples ((16 * (A * B * C) ^ 2 : ℕ) : ℤ)
  L' := ⊤
  legs := (A * B * C).primeFactors
  legs_prime _ hp := Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by rw [inf_top_eq, AddSubgroup.relIndex_self]; norm_num
  up_ne_zero := by
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, Int.natAbs_natCast]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (abc_ne_zero hA hB h))
  down_legs := by rw [inf_top_eq, AddSubgroup.relIndex_self]; simp
  up_legs := by
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, Int.natAbs_natCast,
      primeFactors_disc h (abc_ne_zero hA hB h)]

section FreyMod

variable {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (h : A + B = C)
include hA hB h

theorem freyMod_down : (freyMod A B C hA hB h).down = 1 := by
  show (AddSubgroup.zmultiples ((16 * (A * B * C) ^ 2 : ℕ) : ℤ) ⊓ ⊤).relIndex
    (AddSubgroup.zmultiples ((16 * (A * B * C) ^ 2 : ℕ) : ℤ)) = 1
  rw [inf_top_eq, AddSubgroup.relIndex_self]

theorem freyMod_up : (freyMod A B C hA hB h).up = 16 * (A * B * C) ^ 2 := by
  show (AddSubgroup.zmultiples ((16 * (A * B * C) ^ 2 : ℕ) : ℤ) ⊓ ⊤).relIndex ⊤ = 16 * (A * B * C) ^ 2
  rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, Int.natAbs_natCast]

/-- The legs of the Frey modification are exactly the primes of its index `|Δ|`. -/
theorem freyMod_legs : (freyMod A B C hA hB h).up.primeFactors = (freyMod A B C hA hB h).legs := by
  rw [freyMod_up hA hB h]
  exact primeFactors_disc h (abc_ne_zero hA hB h)

/-- **The change of degree is `log |Δ|`**, `Δ` the discriminant of the Frey curve `y² = x(x − A)(x + B)`. -/
theorem freyMod_degChange :
    (freyMod A B C hA hB h).degChange = Real.log |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| := by
  rw [LegModification.degChange, freyMod_up hA hB h, freyMod_down hA hB h, RH.FreyStitch.freyAB_Δ]
  have hC : ((A : ℚ) + B) = C := by exact_mod_cast h
  rw [hC]
  push_cast
  rw [abs_of_nonneg (by positivity), Real.log_one, sub_zero]

/-- **The product formula at the legs**: `log |Δ| = Σ_{p ∣ ABC} v_p(Δ) log p`. -/
theorem freyMod_product_formula :
    Real.log |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| =
      ∑ p ∈ (A * B * C).primeFactors, localDeg (16 * (A * B * C) ^ 2) p := by
  rw [← freyMod_degChange hA hB h, LegModification.degChange, freyMod_down hA hB h, Nat.cast_one, Real.log_one,
    sub_zero, freyMod_up hA hB h]
  exact log_eq_sum_localDeg (primeFactors_disc h (abc_ne_zero hA hB h)).le

/-- **The Frey modification is never balanced**: `[L : M] = 1 < 16 (ABC)² = [L' : M]`. -/
theorem freyMod_not_balanced : ¬ (freyMod A B C hA hB h).Balanced := by
  rw [LegModification.balanced_iff, freyMod_down hA hB h, freyMod_up hA hB h]
  have := abc_ne_zero hA hB h
  intro h1
  have h2 : 1 ≤ (A * B * C) ^ 2 := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ this)
  omega

end FreyMod

/-- `log rad(n) = Σ_{p ∣ n} log p`. -/
theorem log_radical (n : ℕ) : Real.log (radical n : ℝ) = ∑ p ∈ n.primeFactors, Real.log p := by
  rw [radical, Nat.cast_prod, Real.log_prod]
  · rfl
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- **Instance D: Szpiro in leg form.** For `ε > 0` there is `K > 0` such that for every coprime positive `A + B = C`
the change of degree of the Frey modification, `log |Δ| = Σ_{p ∈ legs} v_p(Δ) log p`, is at most
`(6 + ε) Σ_{p ∈ legs} log p + log K`, the legs being the primes of `ABC`. From OpenAI's abc through
`RH.FreyStitch.freyDiscSzpiro`. -/
theorem frey_szpiro_legs (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C),
      (freyMod A B C hA hB h).degChange ≤
        (6 + ε) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log K := by
  obtain ⟨K, hK⟩ := RH.FreyStitch.freyDiscSzpiro ε hε
  refine ⟨max K 1, by positivity, fun A B C hA hB hAB h => ?_⟩
  have hb := hK A B C hA hB hAB h
  have hR : 0 < (radical (A * B * C) : ℝ) := by exact_mod_cast RH.AbcRow.radical_pos _
  have hRp : 0 < (radical (A * B * C) : ℝ) ^ (6 + ε) := Real.rpow_pos_of_pos hR _
  have hΔpos : 0 < |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| := by
    rw [RH.FreyStitch.freyAB_Δ]
    have := abc_ne_zero hA hB h
    have hAB0 : (A : ℚ) * B * (A + B) ≠ 0 := by
      have hC : ((A : ℚ) + B) = C := by exact_mod_cast h
      rw [hC]
      exact_mod_cast this
    push_cast
    positivity
  have hb' : |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ≤
      max K 1 * (radical (A * B * C) : ℝ) ^ (6 + ε) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRp.le)
  have hlog := Real.log_le_log hΔpos hb'
  rw [Real.log_mul (by positivity) hRp.ne', Real.log_rpow hR, log_radical] at hlog
  rw [freyMod_degChange hA hB h]
  show _ ≤ (6 + ε) * ∑ p ∈ (A * B * C).primeFactors, Real.log p + Real.log (max K 1)
  linarith

/-- **The leg weight is Alpöge's logarithmic radical.** For coprime positive `A + B = C`, the weight
`Σ_{p ∈ legs} log p` of the Frey modification is `logarithmicRadical (A / C)`, Alpöge's truncated counting function at
the point `A/C` of `ℙ¹ ∖ {0, 1, ∞}` (`RH.AbcRow.logarithmicRadical_rat`). On the absolute shtuka: the right side of
Szpiro in leg form is his height inequality's radical term. -/
theorem legWeight_eq_logarithmicRadical {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hAB : Nat.Coprime A B)
    (h : A + B = C) : ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p =
      Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical ((A : ℚ) / (C : ℚ)) := by
  have hc : 0 < C := by omega
  have hAC : Nat.Coprime A C := by
    rw [← h]
    exact Nat.coprime_self_add_right.2 hAB
  have hcop : Nat.Coprime (A : ℤ).natAbs (C : ℤ).natAbs := by simpa using hAC
  have hxnum : ((A : ℚ) / (C : ℚ)).num = A := by
    have := Rat.num_div_eq_of_coprime (a := (A : ℤ)) (b := (C : ℤ)) (by exact_mod_cast hc) hcop
    simpa using this
  have hxden : ((A : ℚ) / (C : ℚ)).den = C := by
    have := Rat.den_div_eq_of_coprime (a := (A : ℤ)) (b := (C : ℤ)) (by exact_mod_cast hc) hcop
    exact_mod_cast (by simpa using this : (((A : ℚ) / (C : ℚ)).den : ℤ) = C)
  have h0 : (A : ℚ) / (C : ℚ) ≠ 0 := div_ne_zero (by exact_mod_cast hA.ne') (by exact_mod_cast hc.ne')
  have h1 : (A : ℚ) / (C : ℚ) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by exact_mod_cast hc.ne')]
    exact_mod_cast (show A ≠ C by omega)
  rw [RH.AbcRow.logarithmicRadical_rat h0 h1, hxnum, hxden, log_radical]
  have hB' : ((A : ℤ) - (C : ℤ)).natAbs = B := by omega
  simp only [Int.natAbs_natCast, hB']
  rw [show A * C * B = A * B * C by ring]
  rfl

/-- **The FLT tree's Frey curve as a modification.** `L = Δℤ ⊆ ℤ`, `Δ = Δ(freyCurveInt P)`, legs the primes of `abc`. -/
noncomputable def freyPackageMod (P : FreyPackage) : LegModification ℤ where
  L := AddSubgroup.zmultiples P.freyCurveInt.Δ
  L' := ⊤
  legs := (P.a * P.b * P.c).natAbs.primeFactors
  legs_prime _ hp := Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by rw [inf_top_eq, AddSubgroup.relIndex_self]; norm_num
  up_ne_zero := by
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples]
    exact Int.natAbs_ne_zero.2 (RH.FreyStitch.freyCurveInt_Δ_ne_zero P)
  down_legs := by rw [inf_top_eq, AddSubgroup.relIndex_self]; simp
  up_legs := by
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples]
    intro ℓ hℓ
    obtain ⟨hℓp, hℓd, -⟩ := Nat.mem_primeFactors.1 hℓ
    have h1 : (ℓ : ℤ) ∣ P.freyCurveInt.Δ := Int.natCast_dvd.2 hℓd
    have h2 := (RH.FreyStitch.dvd_freyΔ_iff P hℓp).1 h1
    exact Nat.mem_primeFactors.2 ⟨hℓp, Int.natCast_dvd.1 h2, Int.natAbs_ne_zero.2 P.habc0⟩

/-- **Instance D with the true conductor.** For `ε > 0` there is `K > 0` such that for every Frey package the change of
degree of its modification, `log |Δ(freyCurveInt P)|`, is at most `(6 + ε) log N + log K`, `N` the conductor of the Frey
curve in Alpöge's definition, and `log N = Σ_{p ∈ legs} log p` (`RH.FreyStitch.conductor_freyCurve`,
`RH.FreyStitch.freyPackage_szpiro`). A Frey package is a solution of `aᵖ + bᵖ = cᵖ`, `p ≥ 5`; by Wiles there are none,
so this form is vacuous, and `frey_szpiro_legs` is the one with content. -/
theorem freyPackage_szpiro_legs (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ P : FreyPackage,
    (freyPackageMod P).degChange ≤
      (6 + ε) * Real.log (Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve) + Real.log K ∧
    Real.log (Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve) =
      ∑ p ∈ (freyPackageMod P).legs, Real.log p := by
  obtain ⟨K, hK⟩ := RH.FreyStitch.freyPackage_szpiro ε hε
  refine ⟨max K 1, by positivity, fun P => ?_⟩
  have hcond : Real.log (Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve) =
      ∑ p ∈ (freyPackageMod P).legs, Real.log p := by
    rw [RH.FreyStitch.conductor_freyCurve, log_radical]
    rfl
  refine ⟨?_, hcond⟩
  have hb := hK P
  have hN : 0 < (Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve : ℝ) := by
    rw [RH.FreyStitch.conductor_freyCurve]
    exact_mod_cast RH.AbcRow.radical_pos _
  set N := Alpoge.SzpiroConjecture.Corollaries.ConductorCount.conductor P.freyCurve
  have hNp : 0 < (N : ℝ) ^ (6 + ε) := Real.rpow_pos_of_pos hN _
  have hΔpos : 0 < (|P.freyCurveInt.Δ| : ℝ) := by
    have := RH.FreyStitch.freyCurveInt_Δ_ne_zero P
    positivity
  have hb' : (|P.freyCurveInt.Δ| : ℝ) ≤ max K 1 * (N : ℝ) ^ (6 + ε) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNp.le)
  have hlog := Real.log_le_log hΔpos hb'
  rw [Real.log_mul (by positivity) hNp.ne', Real.log_rpow hN] at hlog
  have hdeg : (freyPackageMod P).degChange = Real.log (|P.freyCurveInt.Δ| : ℝ) := by
    show Real.log ((AddSubgroup.zmultiples P.freyCurveInt.Δ ⊓ ⊤).relIndex ⊤ : ℝ) -
      Real.log ((AddSubgroup.zmultiples P.freyCurveInt.Δ ⊓ ⊤).relIndex (AddSubgroup.zmultiples P.freyCurveInt.Δ) : ℝ) = _
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, AddSubgroup.relIndex_self, Nat.cast_one,
      Real.log_one, sub_zero, Nat.cast_natAbs, Int.cast_abs]
  rw [hdeg]
  linarith

end Frey

/-! ## 11. The capstone -/

section Capstone

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld ModularCurve

open Classical in
/-- **The absolute shtuka, instances A to D on one structure.**
- (A) At every prime `p`, Kneser's step of E8 is a modification with the one leg `p`, `[L : M] = [L' : M] = p`, the degree
  balanced prime by prime and in total, and the neighbour `L'` again integral and even.
- (A + B) At every prime `p`, E8 is an absolute shtuka (`AbsShtuka`): that modification, the genus of rank 8 as moduli,
  and its Frobenius equation `globalHolonomy_rank8`. No hypothesis.
- (B) For every member `S` of the shtuka family, the Frobenius equation of its moduli is `GlobalHolonomy S.G`, every class
  has `photonCount (8k) p` one-leg modifications at `p`, and `photonCount (2(m + 1)) p` counts the isotropic lines of the
  split space of dimension `2(m + 1)` over `F_p`. With `GlobalHolonomy` and a class map counting a Kneser step, `S` gives
  an absolute shtuka with that step.
- (C) On a quaternion class set, under Čerednik–Drinfeld's matrix identity at `p` and the shift form of the Hecke matrix,
  the one-leg modification at `p` is the adelic shift by `π` and the geometric Frobenius of the supersingular places is
  that shift.
- (D) For every coprime positive `A + B = C`, the Frey discriminant modification has legs exactly the primes of its index
  `|Δ|`, change of degree `log |Δ| = Σ_{legs} v_p(Δ) log p`, is never balanced, its leg weight `Σ_{legs} log p` is
  Alpöge's `logarithmicRadical (A / C)`, and its change of degree is at most `(6 + ε) Σ_{legs} log p + log K` with one
  `K` for all triples. -/
theorem absolute_shtuka :
    (∀ p (hp : p.Prime),
      (e8Kneser p hp).toLegModification.legs = {p} ∧ (e8Kneser p hp).toLegModification.down = p ∧
      (e8Kneser p hp).toLegModification.up = p ∧ (e8Kneser p hp).toLegModification.Balanced ∧
      (e8Kneser p hp).toLegModification.degChange = 0 ∧
      IsIntegral (halfDot 8) (e8Kneser p hp).L' ∧ IsEven (halfDot 8) (e8Kneser p hp).L') ∧
    (∀ p (hp : p.Prime), (e8Shtuka p hp).moduli = ofGenus RH.GluedGenus.rank8 ∧ (e8Shtuka p hp).leg = p ∧
      (e8Shtuka p hp).toLegModification.Balanced ∧ (e8Shtuka p hp).toLegModification.degChange = 0 ∧
      (e8Shtuka p hp).moduli.FrobeniusEquation) ∧
    (∀ k (S : RH.ShtukaFamily.Shtuka k), ((ofGenus S.G).FrobeniusEquation ↔ RH.GluedGenus.GlobalHolonomy S.G) ∧
      (∀ p, p.Prime → ∀ i, (ofGenus S.G).legCount p i = RH.ShtukaFamily.photonCount (8 * k) p) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (K : KneserData B)
        (cls : AddSubgroup V → S.G.ι), 0 < S.G.nbr K.p (cls K.L) (cls K.L') → RH.GluedGenus.GlobalHolonomy S.G →
        ∃ X : AbsShtuka V, X.toLegModification = K.toLegModification ∧ X.moduli = ofGenus S.G) ∧
    (∀ (m p : ℕ) [Fact p.Prime],
      ((((Finset.univ : Finset ((Fin (m + 1) → ZMod p) × (Fin (m + 1) → ZMod p))).filter
        fun v => v.1 ⬝ᵥ v.2 = 0).card : ℕ) : ℤ) - 1 =
          ((p : ℤ) - 1) * (RH.ShtukaFamily.photonCount (2 * (m + 1)) p : ℤ)) ∧
    (∀ {a b : ℚ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K] {N : ℕ} [NeZero N]
      (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
      {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
      {T : ℕ → Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
      {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} [Fintype ↥(ssPlaces p N K)]
      (e : ClassSet U ≃ ↥(ssPlaces p N K)),
      (∀ i j, ssFrobMatrixC p K N data hKr (e i) (e j) = classSetHeckeMatrix U (T p) i j) →
      classSetHeckeMatrix U (T p) =
        Matrix.of (fun i j : ClassSet U => if classSetShift U π j = i then (1 : ℤ) else 0) →
      (cdModuli U T e).PointFrobeniusAt p (frobOnPlacesGeomLevel K N data hKr) (fun c => (e c).1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C),
        (freyMod A B C hA hB h).up.primeFactors = (freyMod A B C hA hB h).legs ∧
        (freyMod A B C hA hB h).legs = (A * B * C).primeFactors ∧
        (freyMod A B C hA hB h).degChange = Real.log |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| ∧
        Real.log |(((RH.FreyStitch.freyAB (A : ℚ) (B : ℚ)).Δ : ℚ) : ℝ)| =
          ∑ p ∈ (A * B * C).primeFactors, localDeg (16 * (A * B * C) ^ 2) p ∧
        ¬ (freyMod A B C hA hB h).Balanced ∧
        ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p =
          Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical ((A : ℚ) / (C : ℚ)) ∧
        (freyMod A B C hA hB h).degChange ≤
          (6 + ε) * ∑ p ∈ (freyMod A B C hA hB h).legs, Real.log p + Real.log K) := by
  refine ⟨fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5, -, h7, h8⟩ := (e8Kneser p hp).kneser_shtuka
      exact ⟨h1, h2, h3, h4, h5, h7, h8⟩,
    fun p hp => ⟨rfl, rfl, (e8Shtuka p hp).balanced_legs.1, (e8Shtuka p hp).balanced_legs.2,
      (e8Shtuka p hp).frobenius⟩,
    fun k S => ⟨frobeniusEquation_ofGenus S.G, fun p hp i => legCount_shtuka S hp i,
      fun K cls hcls hG => ⟨ofShtuka K S cls hcls hG, rfl, rfl⟩⟩,
    fun m p _ => RH.ShtukaFamily.photonCount_isotropic p m,
    by intro a b p _ K _ _ _ N _ data hKr U T π _ e hCD hT; exact (cd_frobenius data hKr e hCD hT).1,
    fun ε hε => ?_⟩
  obtain ⟨K, hK, hb⟩ := frey_szpiro_legs ε hε
  exact ⟨K, hK, fun A B C hA hB hAB h => ⟨freyMod_legs hA hB h, rfl, freyMod_degChange hA hB h,
    freyMod_product_formula hA hB h, freyMod_not_balanced hA hB h, legWeight_eq_logarithmicRadical hA hB hAB h,
    hb A B C hA hB hAB h⟩⟩

end Capstone

/-! ## 12. Instance C from the Čerednik–Drinfeld data -/

section CDData

open scoped TensorProduct Quaternion NumberField Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

open Classical in
/-- **Instance C with no hypothesis on Frobenius.** Under the data of the record's Čerednik–Drinfeld theorem (the definite
algebra ramified exactly at `q'`, a supersingular curve `X₁` with endomorphism ring the maximal order `Λ₁`, the Eichler
order `R` of level `N`, and the matching `e` of its class set with the supersingular places), the moduli of the class
set with the FLT tree's prime Hecke sets `primeHeckeSet R ℓ` at every `ℓ` satisfies the Frobenius equation at the leg
`q'` pointwise: the one-leg modification at `q'` is the shift by a uniformiser `π`, and the geometric Frobenius of the
supersingular places is that shift. The two matrix identities of `cd_frobenius` are discharged by
`CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`
and `QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`. -/
theorem cd_frobenius_of_cerednikDrinfeld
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
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data) [Fintype ↥(ssPlaces q' N κ)] :
    (cdModuli (Submodule.finiteIdeleStabilizer R) (fun ℓ => primeHeckeSet R ℓ) e).PointFrobeniusAt q'
      (frobOnPlacesGeomLevel κ N data hKr) (fun c => (e c).1) := by
  have hEich : IsEichlerOrder R N := ⟨Λ₁, Submodule.conjByFiniteIdele Λ₁ m, hΛ₁, hm, hR, hRN⟩
  obtain ⟨π, -, -, -, -, -, hT, -⟩ :=
    QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt
      (Fact.out : q'.Prime) hdef hEich
  have hCD := fun i j =>
    CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace
      q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr i j
  exact (cd_frobenius (T := fun ℓ => primeHeckeSet R ℓ) data hKr e hCD (by convert hT)).1

end CDData

end RH.AbsoluteShtuka
