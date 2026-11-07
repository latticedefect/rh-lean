import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# SwitchAlgebra: the linear algebra and bookkeeping of the Z-in-Q switch

Tom: "deploy some sonnets to see what works", "what else did we dtest and add a bunch of stuff" (hints register H98).

*Z is Diophantine in Q* (elliotglazer/diophantine-z-q, `manuscripts/quartic_v8.tex`, l. 4773-5135) adds one prime at a time;
at the new prime the localisation image is its own annihilator (`U = U⊥`) in a sum of two hyperbolic sign planes, and the
sign counts move by fixed steps to a terminal dimension one. This file proves the finite pieces of that mechanism:
a self-annihilating subspace of a hyperbolic plane is an axis, and a sign-stable one in two planes splits into one axis per sign;
polarisation detects two signals at one generator; the sign-count steps keep parity, reach total 1 from every odd total and never
from an even one; a central element acting by a scalar `≠ 1` makes every cocycle a coboundary. The analytic input of the
paper, the global duality giving `U = U⊥`, is not here and has no counterpart in the repository.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean`.
Checked with the lean-lsp `lean_run_code` and `lake env lean` at the pin: every theorem below depends on at most
`[propext, Classical.choice, Quot.sound]`.
-/

namespace RH.ZQSwitch

/-- The hyperbolic form on `K × K`: `hypB u v = u.1 * v.2 + u.2 * v.1`. It is the form on the paper's local sign plane `H±`. -/
def hypB {K : Type*} [Field K] (u v : K × K) : K := u.1 * v.2 + u.2 * v.1

/-- Over a field with `2 ≠ 0`, an isotropic vector of the hyperbolic form lies on an axis: `v.1 = 0 ∨ v.2 = 0`. -/
theorem hyp_isotropic_axis {K : Type*} [Field K] [NeZero (2:K)] (v : K × K)
    (hiso : hypB v v = 0) : v.1 = 0 ∨ v.2 = 0 := by
  unfold hypB at hiso
  have h2' : (2:K) ≠ 0 := NeZero.ne 2
  have : (2:K) * (v.1 * v.2) = 0 := by linear_combination hiso
  rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2') with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Over a field with `2 ≠ 0`, a subspace of the hyperbolic plane equal to its own orthogonal is one of the two axes. This is the paper's step `U = U⊥` ⇒ `U±` is an axis, for one sign plane. -/
theorem hyp_lagrangian {K : Type*} [Field K] [NeZero (2:K)] (U : Submodule K (K × K))
    (hU : ∀ v, v ∈ U ↔ ∀ u ∈ U, hypB u v = 0) :
    U = Submodule.span K {((1:K), (0:K))} ∨ U = Submodule.span K {((0:K), (1:K))} := by
  have h2' : (2:K) ≠ 0 := NeZero.ne 2
  have iso : ∀ u ∈ U, u.1 * u.2 = 0 := by
    intro u hu
    have := (hU u).1 hu u hu
    unfold hypB at this
    have : (2:K) * (u.1 * u.2) = 0 := by linear_combination this
    exact (mul_eq_zero.mp this).resolve_left h2'
  by_cases h10 : ((1:K), (0:K)) ∈ U
  · left
    apply le_antisymm
    · intro w hw
      have := (hU w).1 hw _ h10
      unfold hypB at this
      simp at this
      rw [Submodule.mem_span_singleton]
      exact ⟨w.1, by ext <;> simp [this]⟩
    · rw [Submodule.span_le]
      simpa using h10
  · right
    have h01 : ((0:K), (1:K)) ∈ U := by
      have hn : ¬ ∀ u ∈ U, hypB u ((1:K), (0:K)) = 0 := fun h => h10 ((hU _).2 h)
      push Not at hn
      obtain ⟨u, hu, hne⟩ := hn
      unfold hypB at hne
      simp at hne
      have h1 : u.1 = 0 := (mul_eq_zero.mp (iso u hu)).resolve_right hne
      have : u.2 • ((0:K), (1:K)) = u := by ext <;> simp [h1]
      rw [← this] at hu
      have := U.smul_mem (u.2)⁻¹ hu
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    apply le_antisymm
    · intro w hw
      have := (hU w).1 hw _ h01
      unfold hypB at this
      simp at this
      rw [Submodule.mem_span_singleton]
      exact ⟨w.2, by ext <;> simp [this]⟩
    · rw [Submodule.span_le]
      simpa using h01

/-- The orthogonal sum of two hyperbolic planes, `twoB x y = hypB x.1 y.1 + hypB x.2 y.2`: the paper's `H₊ ⊕ H₋`. -/
def twoB {K : Type*} [Field K] (x y : (K × K) × (K × K)) : K :=
  hypB x.1 y.1 + hypB x.2 y.2

/-- Over a field with `2 ≠ 0`, a subspace `U` of `H₊ ⊕ H₋` that is stable under `(x₊, x₋) ↦ (x₊, -x₋)` and equals its own orthogonal is the product of its two slices, and each slice is an axis of its plane. This is the paper's switch at a new prime: a self-annihilating, sign-stable localisation image splits into one axis per sign. -/
theorem two_plane_lagrangian {K : Type*} [Field K] [NeZero (2:K)]
    (U : Submodule K ((K × K) × (K × K)))
    (hσ : ∀ x ∈ U, (x.1, -x.2) ∈ U)
    (hU : ∀ v, v ∈ U ↔ ∀ u ∈ U, twoB u v = 0) :
    (U.comap (LinearMap.inl K (K × K) (K × K)) = Submodule.span K {((1:K), (0:K))} ∨
      U.comap (LinearMap.inl K (K × K) (K × K)) = Submodule.span K {((0:K), (1:K))}) ∧
    (U.comap (LinearMap.inr K (K × K) (K × K)) = Submodule.span K {((1:K), (0:K))} ∨
      U.comap (LinearMap.inr K (K × K) (K × K)) = Submodule.span K {((0:K), (1:K))}) ∧
    U = (U.comap (LinearMap.inl K (K × K) (K × K))).prod
        (U.comap (LinearMap.inr K (K × K) (K × K))) := by
  have h2' : (2:K) ≠ 0 := NeZero.ne 2
  have splitP : ∀ x ∈ U, (x.1, (0 : K × K)) ∈ U := by
    intro x hx
    have h := U.add_mem hx (hσ x hx)
    have := U.smul_mem (2:K)⁻¹ h
    convert this using 1
    ext <;> simp <;> field_simp <;> ring
  have splitM : ∀ x ∈ U, ((0 : K × K), x.2) ∈ U := by
    intro x hx
    have h := U.sub_mem hx (hσ x hx)
    have := U.smul_mem (2:K)⁻¹ h
    convert this using 1
    ext <;> simp <;> field_simp <;> ring
  have orthP : ∀ v, v ∈ U.comap (LinearMap.inl K (K × K) (K × K)) ↔
      ∀ u ∈ U.comap (LinearMap.inl K (K × K) (K × K)), hypB u v = 0 := by
    intro p
    simp only [Submodule.mem_comap, LinearMap.inl_apply]
    constructor
    · intro hp u hu
      have := (hU _).1 hp _ hu
      simpa [twoB, hypB] using this
    · intro h
      rw [hU]
      intro x hx
      have := h x.1 (by simpa using splitP x hx)
      simpa [twoB, hypB] using this
  have orthM : ∀ v, v ∈ U.comap (LinearMap.inr K (K × K) (K × K)) ↔
      ∀ u ∈ U.comap (LinearMap.inr K (K × K) (K × K)), hypB u v = 0 := by
    intro p
    simp only [Submodule.mem_comap, LinearMap.inr_apply]
    constructor
    · intro hp u hu
      have := (hU _).1 hp _ hu
      simpa [twoB, hypB] using this
    · intro h
      rw [hU]
      intro x hx
      have := h x.2 (by simpa using splitM x hx)
      simpa [twoB, hypB] using this
  refine ⟨hyp_lagrangian _ orthP, hyp_lagrangian _ orthM, ?_⟩
  ext x
  simp only [Submodule.mem_prod, Submodule.mem_comap, LinearMap.inl_apply, LinearMap.inr_apply]
  constructor
  · intro hx
    exact ⟨splitP x hx, splitM x hx⟩
  · rintro ⟨h1, h2⟩
    have := U.add_mem h1 h2
    simpa using this

/-- If `M` is closed under addition and `f₁ x * f₂ x = 0` on `M`, then the polarisation `f₁ x * f₂ y + f₁ y * f₂ x` vanishes on the span of `M`. -/
theorem polar_vanish {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f₁ f₂ : V →ₗ[K] K) (M : Set V) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    (h : ∀ x ∈ M, f₁ x * f₂ x = 0) :
    ∀ x ∈ Submodule.span K M, ∀ y ∈ Submodule.span K M,
      f₁ x * f₂ y + f₁ y * f₂ x = 0 := by
  have step1 : ∀ x ∈ M, ∀ y ∈ M, f₁ x * f₂ y + f₁ y * f₂ x = 0 := by
    intro x hx y hy
    have := h _ (hadd x hx y hy)
    have hx' := h x hx
    have hy' := h y hy
    simp only [map_add] at this
    linear_combination this - hx' - hy'
  have step2 : ∀ x ∈ M, ∀ y ∈ Submodule.span K M, f₁ x * f₂ y + f₁ y * f₂ x = 0 := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact step1 x hx y hy
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add]; linear_combination ha + hb
    | smul c a _ ha => simp only [map_smul, smul_eq_mul]; linear_combination c * ha
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact step2 x hx y hy
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add]; linear_combination ha + hb
  | smul c a _ ha => simp only [map_smul, smul_eq_mul]; linear_combination c * ha

/-- Over a field with `2 ≠ 0`, if `M` is closed under addition and each of `f₁, f₂` is nonzero somewhere on the span of `M`, then `f₁ x * f₂ x ≠ 0` for some `x ∈ M`. Two independent signals on a span are seen together at one generator. -/
theorem polar_detect {K V : Type*} [Field K] [NeZero (2:K)] [AddCommGroup V] [Module K V]
    (f₁ f₂ : V →ₗ[K] K) (M : Set V) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    (h1 : ∃ x ∈ Submodule.span K M, f₁ x ≠ 0) (h2 : ∃ y ∈ Submodule.span K M, f₂ y ≠ 0) :
    ∃ x ∈ M, f₁ x * f₂ x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have P := polar_vanish f₁ f₂ M hadd hcon
  obtain ⟨x, hx, hx1⟩ := h1
  obtain ⟨y, hy, hy2⟩ := h2
  have sq : ∀ z ∈ Submodule.span K M, f₁ z * f₂ z = 0 := by
    intro z hz
    have := P z hz z hz
    have h2' : (2:K) ≠ 0 := NeZero.ne 2
    have : (2:K) * (f₁ z * f₂ z) = 0 := by linear_combination this
    exact (mul_eq_zero.mp this).resolve_left h2'
  have a := P x hx y hy
  have b := sq x hx
  have c := sq y hy
  have d : f₂ x = 0 := (mul_eq_zero.mp b).resolve_left hx1
  have e : f₁ y = 0 := (mul_eq_zero.mp c).resolve_right hy2
  rw [d, e] at a
  simp at a
  tauto

/-- The paper's sign-count bookkeeping on `(p, m)` = (number of + signs, number of − signs): the one-sign moves `(p, 0) → (p - 1, 1)`, `(0, m) → (1, m - 1)` for totals at least 2, and the mixed switch `(p, m) → (p - 1, m - 1)` for totals at least 3. -/
inductive Step : ℕ × ℕ → ℕ × ℕ → Prop
  | pos (p : ℕ) (hp : 2 ≤ p) : Step (p, 0) (p - 1, 1)
  | neg (m : ℕ) (hm : 2 ≤ m) : Step (0, m) (1, m - 1)
  | mixed (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (h3 : 3 ≤ p + m) : Step (p, m) (p - 1, m - 1)

/-- A step keeps the total positive and does not increase it. -/
theorem step_total_pos {a b : ℕ × ℕ} (h : Step a b) (ha : 1 ≤ a.1 + a.2) :
    1 ≤ b.1 + b.2 ∧ b.1 + b.2 ≤ a.1 + a.2 := by
  cases h <;> simp <;> omega

/-- A step keeps the parity of the total `p + m`. -/
theorem step_parity {a b : ℕ × ℕ} (h : Step a b) :
    (b.1 + b.2) % 2 = (a.1 + a.2) % 2 := by
  cases h <;> simp <;> omega

/-- Any chain of steps keeps the parity of the total. -/
theorem rtg_parity {a b : ℕ × ℕ} (h : Relation.ReflTransGen Step a b) :
    (b.1 + b.2) % 2 = (a.1 + a.2) % 2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [step_parity hs, ih]

/-- From any `(p, m)` with total `n ≥ 1`, a chain of steps reaches total 1 or 2 with the parity of `n`. -/
theorem reach_small : ∀ n p m : ℕ, p + m = n → 1 ≤ n →
    ∃ q r, Relation.ReflTransGen Step (p, m) (q, r) ∧ (q + r = 1 ∨ q + r = 2) ∧
      (q + r) % 2 = n % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p m hn h1
    by_cases hle : n ≤ 2
    · exact ⟨p, m, Relation.ReflTransGen.refl, by omega, by omega⟩
    · have h3 : 3 ≤ p + m := by omega
      by_cases hm : m = 0
      · subst hm
        have s1 : Step (p, 0) (p - 1, 1) := Step.pos p (by omega)
        have s2 : Step (p - 1, 1) (p - 2, 0) :=
          Step.mixed (p - 1) 1 (by omega) le_rfl (by omega)
        obtain ⟨q, r, hr, hq, hpar⟩ := ih (p - 2) (by omega) (p - 2) 0 rfl (by omega)
        refine ⟨q, r, ?_, hq, by omega⟩
        exact (Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 hr))
      · by_cases hp : p = 0
        · subst hp
          have s1 : Step (0, m) (1, m - 1) := Step.neg m (by omega)
          have s2 : Step (1, m - 1) (0, m - 2) :=
            Step.mixed 1 (m - 1) le_rfl (by omega) (by omega)
          obtain ⟨q, r, hr, hq, hpar⟩ := ih (m - 2) (by omega) 0 (m - 2) (by omega) (by omega)
          refine ⟨q, r, ?_, hq, by omega⟩
          exact (Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 hr))
        · have s : Step (p, m) (p - 1, m - 1) := Step.mixed p m (by omega) (by omega) h3
          obtain ⟨q, r, hr, hq, hpar⟩ := ih (p - 1 + (m - 1)) (by omega) (p - 1) (m - 1) rfl (by omega)
          exact ⟨q, r, Relation.ReflTransGen.head s hr, hq, by omega⟩

/-- From any `(p, m)` of odd total, a chain of steps reaches total 1: the paper's terminal dimension one, our `κ = 1` class. -/
theorem odd_reaches_one (p m : ℕ) (h : (p + m) % 2 = 1) :
    ∃ q r, Relation.ReflTransGen Step (p, m) (q, r) ∧ q + r = 1 := by
  obtain ⟨q, r, hr, hq, hpar⟩ := reach_small (p + m) p m rfl (by omega)
  exact ⟨q, r, hr, by omega⟩

/-- From an even total no chain of steps reaches total 1: the parity obstruction of the switch. -/
theorem even_never_one (p m q r : ℕ) (h : (p + m) % 2 = 0)
    (hr : Relation.ReflTransGen Step (p, m) (q, r)) : q + r ≠ 1 := by
  have := rtg_parity hr
  simp at this; omega

/-- No step leaves a total of 1: the terminal class is final. -/
theorem one_stuck (q r s t : ℕ) (h : q + r = 1) : ¬ Step (q, r) (s, t) := by
  intro hs; cases hs <;> omega

/-- If `b` is a 1-cocycle of `G` in an `R`-module and a central `z` acts as the scalar `c ≠ 1`, then `b` is the coboundary of `(c - 1)⁻¹ • b z`. A central element acting by a scalar other than 1 kills first cohomology, as in the paper's local vanishing. -/
theorem cocycle_coboundary {G R A : Type*} [Group G] [Field R] [AddCommGroup A] [Module R A]
    [DistribMulAction G A] [SMulCommClass R G A]
    (b : G → A) (hb : ∀ g h, b (g * h) = b g + g • b h)
    (z : G) (hz : ∀ g, z * g = g * z) (c : R) (hc : ∀ a : A, z • a = c • a) (hc1 : c ≠ 1) (g : G) :
    b g = g • ((c - 1)⁻¹ • b z) - (c - 1)⁻¹ • b z := by
  have hne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have h : (c - 1) • b g = g • b z - b z := by
    have e := hb z g
    rw [hz g, hb g z, hc] at e
    rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add]
    rw [add_comm, ← e, add_comm]
  calc b g = (c - 1)⁻¹ • ((c - 1) • b g) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (c - 1)⁻¹ • (g • b z - b z) := by rw [h]
    _ = g • ((c - 1)⁻¹ • b z) - (c - 1)⁻¹ • b z := by rw [smul_sub, smul_comm]

/-- Any chain of steps from a positive total keeps the total positive. -/
theorem rtg_pos {a b : ℕ × ℕ} (h : Relation.ReflTransGen Step a b) (ha : 1 ≤ a.1 + a.2) :
    1 ≤ b.1 + b.2 := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact (step_total_pos hs ih).1

/-- From any `(p, m)` of even positive total, a chain of steps reaches total 2. -/
theorem even_reaches_two (p m : ℕ) (h : (p + m) % 2 = 0) (h1 : 1 ≤ p + m) :
    ∃ q r, Relation.ReflTransGen Step (p, m) (q, r) ∧ q + r = 2 := by
  obtain ⟨q, r, hr, hq, hpar⟩ := reach_small (p + m) p m rfl h1
  exact ⟨q, r, hr, by omega⟩

/-- A step from total 2 keeps total 2: the even class has no way down. -/
theorem small_step_keeps_total {a b : ℕ × ℕ} (h : Step a b) (h2 : a.1 + a.2 = 2) :
    b.1 + b.2 = 2 := by
  cases h <;> simp_all

/-- Any chain of steps from total 2 stays at total 2. -/
theorem small_rtg_keeps_total {a b : ℕ × ℕ} (h : Relation.ReflTransGen Step a b) (h2 : a.1 + a.2 = 2) :
    b.1 + b.2 = 2 := by
  induction h with
  | refl => exact h2
  | tail _ hs ih => exact small_step_keeps_total hs ih

/-- The balanced state `(1, 1)` admits no step: the even class ends at one + sign and one − sign. -/
theorem one_one_stuck (s t : ℕ) : ¬ Step (1, 1) (s, t) := by
  intro hs; cases hs; omega

/-- The cocycle identity behind `cocycle_coboundary`: if a central `z` acts as the scalar `c`, then
`(c - 1) • b g = g • b z - b z` for every `g`. -/
theorem cocycle_identity {G R A : Type*} [Group G] [Field R] [AddCommGroup A] [Module R A]
    [DistribMulAction G A]
    (b : G → A) (hb : ∀ g h, b (g * h) = b g + g • b h)
    (z : G) (hz : ∀ g, z * g = g * z) (c : R) (hc : ∀ a : A, z • a = c • a) (g : G) :
    (c - 1) • b g = g • b z - b z := by
  have e := hb z g
  rw [hz g, hb g z, hc] at e
  rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add]
  rw [add_comm, ← e, add_comm]

/-- A product of submodules is linearly equivalent to the product of the two submodules. -/
def prodEquiv' {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    (p : Submodule K M) (q : Submodule K M') : (p.prod q) ≃ₗ[K] p × q where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.2 ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a field with `2 ≠ 0`, the sign-stable self-annihilating subspace of `H₊ ⊕ H₋` in `two_plane_lagrangian` has
dimension exactly 2, one axis per sign: the paper's exact count at a new prime. -/
theorem two_plane_lagrangian_finrank {K : Type*} [Field K] [NeZero (2:K)]
    (U : Submodule K ((K × K) × (K × K)))
    (hσ : ∀ x ∈ U, (x.1, -x.2) ∈ U)
    (hU : ∀ v, v ∈ U ↔ ∀ u ∈ U, twoB u v = 0) :
    Module.finrank K U = 2 := by
  obtain ⟨hP, hM, hprod⟩ := two_plane_lagrangian U hσ hU
  have one : ∀ A : Submodule K (K × K), (A = Submodule.span K {((1:K), (0:K))} ∨
      A = Submodule.span K {((0:K), (1:K))}) → Module.finrank K A = 1 := by
    rintro A (rfl | rfl) <;> exact finrank_span_singleton (by simp)
  have : Module.finrank K U = Module.finrank K ((U.comap (LinearMap.inl K (K × K) (K × K))).prod
      (U.comap (LinearMap.inr K (K × K) (K × K)))) := by
    conv_lhs => rw [hprod]
  rw [this, (prodEquiv' _ _).finrank_eq, Module.finrank_prod, one _ hP, one _ hM]

end RH.ZQSwitch
