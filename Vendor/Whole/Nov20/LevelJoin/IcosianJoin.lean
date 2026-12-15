-- MOVED from intake/raw/plans_2026-11-20/level_join/IcosianJoin.lean@b75b7a677 (whole file, raw).
import Mathlib
import Definitions.Def_RH_Lattice_IcosianGroup

/-!
# The level join on the icosian tower

The classes of Eichler orders of level `𝔩` in a maximal order of class number one are the orbits of its units modulo
`±1` on the projective line over the residue field. Burnside's lemma, with the fixed-point profile of the group (an element
of order `n > 1` fixes `1 + χ(𝔩)` points, `χ` the symbol of the cyclotomic CM field its eigenvalues generate), gives the
count of classes as the mass plus the weights at `𝔩` of the CM fields: for the icosians (`A₅`, profile `1 + 15 + 20 + 24`)
`h − (N + 1)/60 = (1 + χ₄)/4 + (1 + χ₃)/3 + (2/5)(1 + χ₅)`. The action on the projective line is not modelled here; the
count is stated for any finite action with the profile, and the profile of the record's 120 icosians is checked.
-/

namespace RH.LevelJoin.Icosian

open MulAction

/-! ## L1 Burnside with a profile -/

/-- For a finite group `G` acting on a finite `X`, if `G` is `{1}` together with three disjoint sets `S₂, S₃, S₅` whose
elements fix `f₂, f₃, f₅` points each, then (number of orbits) · `|G|` = `|X| + |S₂| f₂ + |S₃| f₃ + |S₅| f₅`. On the proof
path it is the count of the classes of Eichler orders of a level from the units' fixed points on the projective line. -/
theorem burnside_profile {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq G]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (S₂ S₃ S₅ : Finset G) (f₂ f₃ f₅ : ℕ)
    (h₂ : (1 : G) ∉ S₂) (h₃ : (1 : G) ∉ S₃) (h₅ : (1 : G) ∉ S₅)
    (d₂₃ : Disjoint S₂ S₃) (d₂₅ : Disjoint S₂ S₅) (d₃₅ : Disjoint S₃ S₅)
    (hcov : ∀ g : G, g = 1 ∨ g ∈ S₂ ∨ g ∈ S₃ ∨ g ∈ S₅)
    (hf₂ : ∀ g ∈ S₂, Fintype.card (fixedBy X g) = f₂) (hf₃ : ∀ g ∈ S₃, Fintype.card (fixedBy X g) = f₃)
    (hf₅ : ∀ g ∈ S₅, Fintype.card (fixedBy X g) = f₅) :
    Fintype.card (Quotient (orbitRel G X)) * Fintype.card G
      = Fintype.card X + S₂.card * f₂ + S₃.card * f₃ + S₅.card * f₅ := by
  rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group G X]
  have huniv : (Finset.univ : Finset G) = insert 1 (S₂ ∪ S₃ ∪ S₅) := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    rcases hcov g with h | h | h | h <;> tauto
  have h1 : (1 : G) ∉ S₂ ∪ S₃ ∪ S₅ := by simp [h₂, h₃, h₅]
  have hd : Disjoint (S₂ ∪ S₃) S₅ := Finset.disjoint_union_left.2 ⟨d₂₅, d₃₅⟩
  rw [huniv, Finset.sum_insert h1, Finset.sum_union hd, Finset.sum_union d₂₃,
    Finset.sum_congr rfl hf₂, Finset.sum_congr rfl hf₃, Finset.sum_congr rfl hf₅]
  simp only [Finset.sum_const, smul_eq_mul]
  have hX : Fintype.card (fixedBy X (1 : G)) = Fintype.card X := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => by simp))]
  rw [hX]; ring

/-- The icosian profile: `G` is `{1}` and three disjoint sets of sizes `15, 20, 24` fixing `f₂, f₃, f₅` points each; then
`60 · (number of orbits) = |X| + 15 f₂ + 20 f₃ + 24 f₅`. On the proof path it is the class count of the icosian Eichler
orders of a level (the units modulo `±1` are `A₅`). -/
theorem burnside_icosian {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq G]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (S₂ S₃ S₅ : Finset G) (f₂ f₃ f₅ : ℕ)
    (h₂ : (1 : G) ∉ S₂) (h₃ : (1 : G) ∉ S₃) (h₅ : (1 : G) ∉ S₅)
    (d₂₃ : Disjoint S₂ S₃) (d₂₅ : Disjoint S₂ S₅) (d₃₅ : Disjoint S₃ S₅)
    (hcov : ∀ g : G, g = 1 ∨ g ∈ S₂ ∨ g ∈ S₃ ∨ g ∈ S₅)
    (c₂ : S₂.card = 15) (c₃ : S₃.card = 20) (c₅ : S₅.card = 24)
    (hf₂ : ∀ g ∈ S₂, Fintype.card (fixedBy X g) = f₂) (hf₃ : ∀ g ∈ S₃, Fintype.card (fixedBy X g) = f₃)
    (hf₅ : ∀ g ∈ S₅, Fintype.card (fixedBy X g) = f₅) :
    60 * Fintype.card (Quotient (orbitRel G X)) = Fintype.card X + 15 * f₂ + 20 * f₃ + 24 * f₅ := by
  have hG : Fintype.card G = 60 := by
    have huniv : (Finset.univ : Finset G) = insert 1 (S₂ ∪ S₃ ∪ S₅) := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      rcases hcov g with h | h | h | h <;> tauto
    have h1 : (1 : G) ∉ S₂ ∪ S₃ ∪ S₅ := by simp [h₂, h₃, h₅]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem h1,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d₂₅, d₃₅⟩),
      Finset.card_union_of_disjoint d₂₃, c₂, c₃, c₅]
  have := burnside_profile S₂ S₃ S₅ f₂ f₃ f₅ h₂ h₃ h₅ d₂₃ d₂₅ d₃₅ hcov hf₂ hf₃ hf₅
  rw [hG, c₂, c₃, c₅] at this
  linarith

/-- The Hurwitz profile: `G` is `{1}` and two disjoint sets of sizes `3, 8` fixing `f₂, f₃` points each; then
`12 · (number of orbits) = |X| + 3 f₂ + 8 f₃`. On the proof path it is the class count of the Eichler orders of odd level
`p` in the Hurwitz order over `ℚ` (the units modulo `±1` are `A₄`). -/
theorem burnside_hurwitz {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq G]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (S₂ S₃ : Finset G) (f₂ f₃ : ℕ)
    (h₂ : (1 : G) ∉ S₂) (h₃ : (1 : G) ∉ S₃) (d₂₃ : Disjoint S₂ S₃)
    (hcov : ∀ g : G, g = 1 ∨ g ∈ S₂ ∨ g ∈ S₃)
    (c₂ : S₂.card = 3) (c₃ : S₃.card = 8)
    (hf₂ : ∀ g ∈ S₂, Fintype.card (fixedBy X g) = f₂) (hf₃ : ∀ g ∈ S₃, Fintype.card (fixedBy X g) = f₃) :
    12 * Fintype.card (Quotient (orbitRel G X)) = Fintype.card X + 3 * f₂ + 8 * f₃ := by
  have := burnside_profile S₂ S₃ ∅ f₂ f₃ 0 h₂ h₃ (by simp) d₂₃ (by simp) (by simp)
    (fun g => by rcases hcov g with h | h | h <;> tauto) hf₂ hf₃ (by simp)
  have hG : Fintype.card G = 12 := by
    have huniv : (Finset.univ : Finset G) = insert 1 (S₂ ∪ S₃) := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      rcases hcov g with h | h | h <;> tauto
    have h1 : (1 : G) ∉ S₂ ∪ S₃ := by simp [h₂, h₃]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem h1, Finset.card_union_of_disjoint d₂₃, c₂, c₃]
  rw [hG, c₂, c₃] at this
  simp at this
  linarith

/-- The octahedral profile: `G` is `{1}` and three disjoint sets of sizes `9, 8, 6` fixing `f₂, f₃, f₄` points each; then
`24 · (number of orbits) = |X| + 9 f₂ + 8 f₃ + 6 f₄`. On the proof path it is the class count of the Eichler orders of the
octahedral order over `ℚ(√2)` (the units modulo `±1` are `S₄`; the elements of order 4 read `ℚ(ζ₈)`). -/
theorem burnside_octahedral {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq G]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (S₂ S₃ S₄ : Finset G) (f₂ f₃ f₄ : ℕ)
    (h₂ : (1 : G) ∉ S₂) (h₃ : (1 : G) ∉ S₃) (h₄ : (1 : G) ∉ S₄)
    (d₂₃ : Disjoint S₂ S₃) (d₂₄ : Disjoint S₂ S₄) (d₃₄ : Disjoint S₃ S₄)
    (hcov : ∀ g : G, g = 1 ∨ g ∈ S₂ ∨ g ∈ S₃ ∨ g ∈ S₄)
    (c₂ : S₂.card = 9) (c₃ : S₃.card = 8) (c₄ : S₄.card = 6)
    (hf₂ : ∀ g ∈ S₂, Fintype.card (fixedBy X g) = f₂) (hf₃ : ∀ g ∈ S₃, Fintype.card (fixedBy X g) = f₃)
    (hf₄ : ∀ g ∈ S₄, Fintype.card (fixedBy X g) = f₄) :
    24 * Fintype.card (Quotient (orbitRel G X)) = Fintype.card X + 9 * f₂ + 8 * f₃ + 6 * f₄ := by
  have hG : Fintype.card G = 24 := by
    have huniv : (Finset.univ : Finset G) = insert 1 (S₂ ∪ S₃ ∪ S₄) := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      rcases hcov g with h | h | h | h <;> tauto
    have h1 : (1 : G) ∉ S₂ ∪ S₃ ∪ S₄ := by simp [h₂, h₃, h₄]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem h1,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d₂₄, d₃₄⟩),
      Finset.card_union_of_disjoint d₂₃, c₂, c₃, c₄]
  have := burnside_profile S₂ S₃ S₄ f₂ f₃ f₄ h₂ h₃ h₄ d₂₃ d₂₄ d₃₄ hcov hf₂ hf₃ hf₄
  rw [hG, c₂, c₃, c₄] at this
  linarith

/-! ## L2 The count -/

/-- If `60 h = (N + 1) + 15 f₂ + 20 f₃ + 24 f₅` with `f_k = 1 + χ_k` (integers), then
`h − (N + 1)/60 = (1 + χ₄)/4 + (1 + χ₃)/3 + (2/5)(1 + χ₅)`. On the proof path it is a level's class number minus the
icosian mass, read as the weights at that level of the three cyclotomic CM fields `F(i)`, `F(√−3)`, `ℚ(ζ₅)` over `ℚ(√5)`. -/
theorem count_sub_mass (h N f₂ f₃ f₅ : ℕ) (χ₄ χ₃ χ₅ : ℤ)
    (hh : 60 * h = (N + 1) + 15 * f₂ + 20 * f₃ + 24 * f₅)
    (e₂ : (f₂ : ℤ) = 1 + χ₄) (e₃ : (f₃ : ℤ) = 1 + χ₃) (e₅ : (f₅ : ℤ) = 1 + χ₅) :
    (h : ℝ) - ((N : ℝ) + 1) / 60 = (1 + χ₄) / 4 + (1 + χ₃) / 3 + 2 / 5 * (1 + χ₅) := by
  have hR : (60 : ℝ) * h = (N + 1) + 15 * f₂ + 20 * f₃ + 24 * f₅ := by exact_mod_cast hh
  have r₂ : (f₂ : ℝ) = 1 + χ₄ := by exact_mod_cast e₂
  have r₃ : (f₃ : ℝ) = 1 + χ₃ := by exact_mod_cast e₃
  have r₅ : (f₅ : ℝ) = 1 + χ₅ := by exact_mod_cast e₅
  rw [r₂, r₃, r₅] at hR
  linarith

/-- The orbit form: for an action with the icosian profile on a set of `N + 1` points, each element of `S_k` fixing
`1 + χ_k` points, (number of orbits) `− (N + 1)/60 = (1 + χ₄)/4 + (1 + χ₃)/3 + (2/5)(1 + χ₅)`. On the proof path it is
L1 and L2 together: the class number of the icosian Eichler order of a level, minus the mass, is the CM weights there. -/
theorem orbits_sub_mass {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq G]
    [∀ g : G, Fintype (fixedBy X g)] [Fintype (Quotient (orbitRel G X))]
    (S₂ S₃ S₅ : Finset G) (N f₂ f₃ f₅ : ℕ) (χ₄ χ₃ χ₅ : ℤ)
    (h₂ : (1 : G) ∉ S₂) (h₃ : (1 : G) ∉ S₃) (h₅ : (1 : G) ∉ S₅)
    (d₂₃ : Disjoint S₂ S₃) (d₂₅ : Disjoint S₂ S₅) (d₃₅ : Disjoint S₃ S₅)
    (hcov : ∀ g : G, g = 1 ∨ g ∈ S₂ ∨ g ∈ S₃ ∨ g ∈ S₅)
    (c₂ : S₂.card = 15) (c₃ : S₃.card = 20) (c₅ : S₅.card = 24) (hX : Fintype.card X = N + 1)
    (hf₂ : ∀ g ∈ S₂, Fintype.card (fixedBy X g) = f₂) (hf₃ : ∀ g ∈ S₃, Fintype.card (fixedBy X g) = f₃)
    (hf₅ : ∀ g ∈ S₅, Fintype.card (fixedBy X g) = f₅)
    (e₂ : (f₂ : ℤ) = 1 + χ₄) (e₃ : (f₃ : ℤ) = 1 + χ₃) (e₅ : (f₅ : ℤ) = 1 + χ₅) :
    (Fintype.card (Quotient (orbitRel G X)) : ℝ) - ((N : ℝ) + 1) / 60
      = (1 + χ₄) / 4 + (1 + χ₃) / 3 + 2 / 5 * (1 + χ₅) := by
  have := burnside_icosian S₂ S₃ S₅ f₂ f₃ f₅ h₂ h₃ h₅ d₂₃ d₂₅ d₃₅ hcov c₂ c₃ c₅ hf₂ hf₃ hf₅
  rw [hX] at this
  exact count_sub_mass _ N f₂ f₃ f₅ χ₄ χ₃ χ₅ this e₂ e₃ e₅

/-! ## L3 The profile of the record's 120 icosians -/

open GoldenIcosian

/-- `-u` in the record's doubled coordinates. -/
def neg8 (p : Q8) : Q8 := ⟨-p.x0, -p.x1, -p.x2, -p.x3⟩

/-- The `n`-th power of an icosian in the record's doubled coordinates, each step required to be exact (as `evalWord`). -/
def powO (u : Q8) : ℕ → Option Q8
  | 0 => some one0
  | n + 1 =>
    match powO u n with
    | none => none
    | some r =>
      let raw := u.mulRaw r
      if raw = raw.half.twice then some raw.half else none

/-- The order modulo `±1`: the least `n ∈ {1, …, 5}` with `u^n = ±1` (`0` if none). -/
def ordPM (u : Q8) : ℕ :=
  ([1, 2, 3, 4, 5].find? fun n => powO u n == some one0 || powO u n == some (neg8 one0)).getD 0

/-- The record's 120 icosians have `2, 30, 40, 48` elements of order `1, 2, 3, 5` modulo `±1`, and `u ↦ −u` maps the list
to itself without fixed points and keeps the order: modulo `±1` the profile is `1, 15, 20, 24`. On the proof path it is
the profile `(15, 20, 24)` that L1 needs for the icosian Eichler orders. -/
theorem units_profile :
    (units.filter (fun u => ordPM u = 1)).length = 2 ∧ (units.filter (fun u => ordPM u = 2)).length = 30 ∧
    (units.filter (fun u => ordPM u = 3)).length = 40 ∧ (units.filter (fun u => ordPM u = 5)).length = 48 ∧
    units.all (fun u => decide (neg8 u ∈ units) && decide (neg8 u ≠ u) && ordPM (neg8 u) == ordPM u) = true ∧
    units.Nodup ∧ units.length = 120 := by
  decide +kernel

end RH.LevelJoin.Icosian

namespace RH.LevelJoin.Icosian

/-! ## L4 The level sum -/

/-- For any weight `w` on a finite set of levels, if at each level `60 h = (N + 1) + 15 f₂ + 20 f₃ + 24 f₅` with
`f_k = 1 + χ_k`, then `Σ w (h − (N + 1)/60) = ¼ Σ w (1 + χ₄) + ⅓ Σ w (1 + χ₃) + ⅖ Σ w (1 + χ₅)`. On the proof path it
pairs a window's weights with the icosian levels: the level comb of class number minus mass is the three CM swap weights. -/
theorem level_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (h N f₂ f₃ f₅ : ι → ℕ) (χ₄ χ₃ χ₅ : ι → ℤ)
    (hh : ∀ i ∈ s, 60 * h i = (N i + 1) + 15 * f₂ i + 20 * f₃ i + 24 * f₅ i)
    (e₂ : ∀ i ∈ s, (f₂ i : ℤ) = 1 + χ₄ i) (e₃ : ∀ i ∈ s, (f₃ i : ℤ) = 1 + χ₃ i)
    (e₅ : ∀ i ∈ s, (f₅ i : ℤ) = 1 + χ₅ i) :
    ∑ i ∈ s, w i * ((h i : ℝ) - ((N i : ℝ) + 1) / 60)
      = 1 / 4 * ∑ i ∈ s, w i * (1 + (χ₄ i : ℝ)) + 1 / 3 * ∑ i ∈ s, w i * (1 + (χ₃ i : ℝ))
        + 2 / 5 * ∑ i ∈ s, w i * (1 + (χ₅ i : ℝ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [count_sub_mass (h i) (N i) (f₂ i) (f₃ i) (f₅ i) (χ₄ i) (χ₃ i) (χ₅ i) (hh i hi) (e₂ i hi) (e₃ i hi) (e₅ i hi)]
  ring

end RH.LevelJoin.Icosian

#print axioms RH.LevelJoin.Icosian.burnside_profile
#print axioms RH.LevelJoin.Icosian.burnside_icosian
#print axioms RH.LevelJoin.Icosian.burnside_hurwitz
#print axioms RH.LevelJoin.Icosian.burnside_octahedral
#print axioms RH.LevelJoin.Icosian.count_sub_mass
#print axioms RH.LevelJoin.Icosian.orbits_sub_mass
#print axioms RH.LevelJoin.Icosian.units_profile
#print axioms RH.LevelJoin.Icosian.level_sum
