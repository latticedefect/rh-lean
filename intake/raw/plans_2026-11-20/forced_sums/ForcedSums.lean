-- rh-lean's own (2026-11-20; Tom: "Yes, prove them"). The CM-type forced sums of the alpo.ge map (their
-- `Formalism/StatementCM.lean`: `TwoTypes`, `ForcedSumIdentity`, the lower half of `ForcedSumCM`), stated and proved
-- here on our objects: the Guinand–Weil sum `Gz` and its Riesz sum `Sz` of the sealed `GzDoor`. A CM type of
-- `ℚ(ζ_l)` is a set `Φ` of classes mod `l` holding exactly one of each pair `{g, −g}`; with its dual type `Φ*` the
-- classes `σ ≠ ±1` split into those `Φ` counts and those `Φ*` counts, so the Riesz sum dominates the two class sums
-- (`classSum_add_le`), and lower bounds on the class sums give a lower bound on `Gz` and RH through `GzDoor`.
-- Compiled with `lake env lean` against the built `Vendor.Whole.Nov20.GzDoor`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov20.GzDoor

set_option autoImplicit false
noncomputable section
open scoped ArithmeticFunction
attribute [local instance] Classical.propDecidable

namespace RH.ForcedSums

open RH.GzDoor (Sz Gz)

variable {l : ℕ}

/-! ### CM types of `ℚ(ζ_l)` and their duals -/

/-- A CM type of `ℚ(ζ_l)`: a set of classes mod `l` holding exactly one class of each pair `{g, −g}`. -/
def IsCMType (Φ : Finset (ZMod l)ˣ) : Prop := ∀ g : (ZMod l)ˣ, g ∈ Φ ↔ -g ∉ Φ

/-- The dual type: `1` together with the negatives of the classes of `Φ` other than `1`. -/
def dualType (Φ : Finset (ZMod l)ˣ) : Finset (ZMod l)ˣ := insert 1 ((Φ.erase 1).image (fun g => -g))

/-- The classes a type counts: those outside it, other than `−1`. -/
def Counts (Φ : Finset (ZMod l)ˣ) (σ : (ZMod l)ˣ) : Prop := σ ∉ Φ ∧ σ ≠ -1

/-- `n` is a unit mod `l` lying in a class that `Φ` counts. -/
def CountedBy (Φ : Finset (ZMod l)ˣ) (n : ℕ) : Prop := ∃ h : IsUnit (n : ZMod l), Counts Φ h.unit

/-- The class sum `Σ_{n ≤ a/b, n counted by Φ} Λ(n)(a/n − b)`: the Riesz sum restricted to the classes `Φ` counts. -/
def classSum (l : ℕ) (Φ : Finset (ZMod l)ˣ) (a b : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊a / b⌋₊).filter (CountedBy Φ), Λ n * (a / n - b)

lemma units_neg_one_ne_one (hl : 3 ≤ l) : (-1 : (ZMod l)ˣ) ≠ 1 := by
  intro h
  have h2 : ((-1 : (ZMod l)ˣ) : ZMod l) = ((1 : (ZMod l)ˣ) : ZMod l) := by rw [h]
  simp only [Units.val_neg, Units.val_one] at h2
  have : Fact (2 < l) := ⟨by omega⟩
  exact ZMod.neg_one_ne_one h2

lemma mem_dualType (Φ : Finset (ZMod l)ˣ) (g : (ZMod l)ˣ) :
    g ∈ dualType Φ ↔ g = 1 ∨ (-g ∈ Φ ∧ -g ≠ 1) := by
  unfold dualType
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h, ⟨hne, hmem⟩, rfl⟩)
    · exact Or.inl h
    · right; rw [neg_neg]; exact ⟨hmem, hne⟩
  · rintro (h | ⟨hmem, hne⟩)
    · exact Or.inl h
    · right; exact ⟨-g, ⟨hne, hmem⟩, neg_neg g⟩

/-- **Two types.** For `l ≥ 3`, the dual of a CM type is a CM type containing `1`, and on the classes
`σ ≠ ±1` it counts exactly the classes the type does not count. On the proof path it splits the classes mod `l`
between `Φ` and `Φ*` in the forced sum. -/
theorem twoTypes (hl : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) :
    IsCMType (dualType Φ) ∧ 1 ∈ dualType Φ ∧
      ∀ σ : (ZMod l)ˣ, σ ≠ 1 → σ ≠ -1 → (Counts Φ σ ↔ ¬ Counts (dualType Φ) σ) := by
  have hn1 := units_neg_one_ne_one hl
  have key : ∀ σ : (ZMod l)ˣ, σ ≠ 1 → σ ≠ -1 → (σ ∈ dualType Φ ↔ σ ∉ Φ) := by
    intro σ hσ1 hσ2
    have hne : -σ ≠ 1 := fun h => hσ2 (by rw [← neg_neg σ, h])
    rw [mem_dualType]
    have := hΦ σ
    constructor
    · rintro (h | ⟨hm, -⟩)
      · exact absurd h hσ1
      · tauto
    · intro h; right; exact ⟨by tauto, hne⟩
  have one_mem : (1 : (ZMod l)ˣ) ∈ dualType Φ := (mem_dualType Φ 1).2 (Or.inl rfl)
  have neg_one_not : (-1 : (ZMod l)ˣ) ∉ dualType Φ := by
    rw [mem_dualType]
    rintro (h | ⟨-, h⟩)
    · exact hn1 h
    · exact h (neg_neg 1)
  refine ⟨?_, one_mem, ?_⟩
  · intro g
    by_cases hg1 : g = 1
    · subst hg1; exact ⟨fun _ => neg_one_not, fun _ => one_mem⟩
    by_cases hg2 : g = -1
    · subst hg2; rw [neg_neg]; exact ⟨fun h => absurd h neg_one_not, fun h => absurd one_mem h⟩
    have hng1 : -g ≠ 1 := fun h => hg2 (by rw [← neg_neg g, h])
    have hng2 : -g ≠ -1 := fun h => hg1 (neg_injective h)
    rw [key g hg1 hg2, key (-g) hng1 hng2]
    have := hΦ g
    tauto
  · intro σ hσ1 hσ2
    unfold Counts
    rw [key σ hσ1 hσ2]
    tauto

/-- No integer is counted by both a CM type containing `1` and its dual. -/
lemma not_counted_both (hl : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) (h1 : 1 ∈ Φ) (n : ℕ) :
    ¬ (CountedBy Φ n ∧ CountedBy (dualType Φ) n) := by
  rintro ⟨⟨h, hc⟩, ⟨h', hc'⟩⟩
  have e : h'.unit = h.unit := rfl
  rw [e] at hc'
  have hσ1 : h.unit ≠ 1 := fun e1 => hc.1 (e1 ▸ h1)
  obtain ⟨-, -, hD⟩ := twoTypes hl Φ hΦ
  exact (hD h.unit hσ1 hc.2).1 hc hc'

/-! ### The forced sum -/

/-- `b · Sz(a/b) = Σ_{n ≤ a/b} Λ(n)(a/n − b)`. -/
lemma mul_Sz_div (a b : ℝ) (hb : 0 < b) :
    b * Sz (a / b) = ∑ n ∈ Finset.Icc 1 ⌊a / b⌋₊, Λ n * (a / n - b) := by
  unfold Sz
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  field_simp

lemma term_nonneg {a b : ℝ} (hb : 0 < b) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊a / b⌋₊) :
    0 ≤ Λ n * (a / n - b) := by
  have h := Finset.mem_Icc.mp hn
  have hn1 : (0 : ℝ) < n := by exact_mod_cast h.1
  have hab0 : 0 ≤ a / b := by
    by_contra hneg
    have : ⌊a / b⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have hab : (n : ℝ) ≤ a / b := (Nat.cast_le.mpr h.2).trans (Nat.floor_le hab0)
  have hb' : b ≤ a / n := by
    rw [le_div_iff₀ hn1]
    rw [le_div_iff₀ hb] at hab
    linarith
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)

/-- **The forced sum dominates the two class sums.** For `l ≥ 3`, a CM type `Φ` containing `1` and `b > 0`, the Riesz
sum `b · Sz(a/b)` is at least the class sum of `Φ` plus that of `Φ*`: the remainder `R` of `ForcedSumCM` is
nonnegative. On the proof path it turns lower bounds on the class sums into a lower bound on `Sz`, hence on `Gz`. -/
theorem classSum_add_le (hl : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) (h1 : 1 ∈ Φ) (a b : ℝ) (hb : 0 < b) :
    classSum l Φ a b + classSum l (dualType Φ) a b ≤ b * Sz (a / b) := by
  rw [mul_Sz_div a b hb]
  unfold classSum
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun n _ hn hn' =>
    not_counted_both hl Φ hΦ h1 n ⟨hn, hn'⟩)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (fun n hn _ => term_nonneg hb hn)

/-- **The forced-sum identity.** `b · Sz(a/b) = a (log(a/b) − 1 − γ) + b · Gz(a/b)` for `b > 0`. On the proof path it
reads the forced sum's main term off `Gz`. -/
theorem forcedSumIdentity (a b : ℝ) (hb : 0 < b) :
    b * Sz (a / b) = a * (Real.log (a / b) - 1 - Real.eulerMascheroniConstant) + b * Gz (a / b) := by
  unfold Gz
  field_simp
  ring

/-! ### The door -/

/-- **Lower bounds on the CM-class sums give RH.** If for every `ε > 0` there are `C, X0` such that at every `x ≥ X0`
some modulus `l ≥ 3` and CM type `Φ ∋ 1` have class sums `Σ_{n ≤ x} Λ(n)(x/n − 1)` over the classes `Φ` and `Φ*`
count adding to at least `x log x − (1 + γ) x − C x^{½+ε}`, then `RiemannHypothesis`. On the proof path it is the
alpo.ge engine's forced-sum step read as a door of ours: the class sums dominate `Gz` from below (`classSum_add_le`)
and `GzDoor` concludes. -/
theorem riemannHypothesis_of_classSum_lower
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∃ (l : ℕ) (Φ : Finset (ZMod l)ˣ),
      3 ≤ l ∧ IsCMType Φ ∧ 1 ∈ Φ ∧
      x * Real.log x - (1 + Real.eulerMascheroniConstant) * x - C * x ^ (1 / 2 + ε)
        ≤ classSum l Φ x 1 + classSum l (dualType Φ) x 1) :
    _root_.RiemannHypothesis := by
  refine RH.GzDoor.riemannHypothesis_of_Gz_bound (-1) (Or.inr rfl) (fun ε hε => ?_)
  obtain ⟨C, X0, hC⟩ := h ε hε
  refine ⟨C, X0, fun x hx => ?_⟩
  obtain ⟨l, Φ, hl, hΦ, h1, hlow⟩ := hC x hx
  have hle := classSum_add_le hl Φ hΦ h1 x 1 one_pos
  rw [div_one, one_mul] at hle
  unfold Gz
  linarith

end RH.ForcedSums

#print axioms RH.ForcedSums.twoTypes
#print axioms RH.ForcedSums.classSum_add_le
#print axioms RH.ForcedSums.forcedSumIdentity
#print axioms RH.ForcedSums.riemannHypothesis_of_classSum_lower
