-- MOVED from intake/raw/plans_2026-11-20/forced_sums/ForcedSums.lean@b75b7a677 (whole file, raw).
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

/-! ### The remainder and its upper bound -/

/-- A sum split along two disjoint predicates and the rest. -/
lemma sum_three (s : Finset ℕ) (f : ℕ → ℝ) (P Q : ℕ → Prop) (hPQ : ∀ n, ¬(P n ∧ Q n)) :
    ∑ n ∈ s, f n = ∑ n ∈ s.filter P, f n + ∑ n ∈ s.filter Q, f n
      + ∑ n ∈ s.filter (fun n => ¬P n ∧ ¬Q n), f n := by
  rw [← Finset.sum_filter_add_sum_filter_not s P f,
    ← Finset.sum_filter_add_sum_filter_not (s.filter (fun n => ¬ P n)) Q f,
    Finset.filter_filter, Finset.filter_filter]
  have h1 : s.filter (fun n => ¬P n ∧ Q n) = s.filter Q :=
    Finset.filter_congr (fun n _ => ⟨fun h => h.2, fun h => ⟨fun hp => hPQ n ⟨hp, h⟩, h⟩⟩)
  rw [h1]; ring

/-- The remainder of the forced sum: the Riesz sum over the integers neither type counts. -/
def restSum (l : ℕ) (Φ : Finset (ZMod l)ˣ) (a b : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊a / b⌋₊).filter (fun n => ¬ CountedBy Φ n ∧ ¬ CountedBy (dualType Φ) n),
    Λ n * (a / n - b)

/-- `b · Sz(a/b)` is the class sum of `Φ`, that of `Φ*`, and the remainder. -/
theorem mul_Sz_div_eq (hl : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) (h1 : 1 ∈ Φ) (a b : ℝ)
    (hb : 0 < b) :
    b * Sz (a / b) = classSum l Φ a b + classSum l (dualType Φ) a b + restSum l Φ a b := by
  rw [mul_Sz_div a b hb]
  unfold classSum restSum
  exact sum_three _ _ _ _ (fun n => not_counted_both hl Φ hΦ h1 n)

/-- For a prime `l ≥ 3`, an integer neither type counts lies in the class `0`, `1` or `−1` mod `l`. -/
lemma rest_cases (hl : l.Prime) (hl3 : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) {n : ℕ}
    (hn : ¬ CountedBy Φ n ∧ ¬ CountedBy (dualType Φ) n) :
    l ∣ n ∨ (1 ≤ n → l ∣ n - 1) ∨ l ∣ n + 1 := by
  have : Fact l.Prime := ⟨hl⟩
  by_cases hu : IsUnit (n : ZMod l)
  · obtain ⟨-, -, hD⟩ := twoTypes hl3 Φ hΦ
    by_cases e1 : hu.unit = 1
    · right; left
      intro hn1
      have hv : (n : ZMod l) = 1 := by have := congrArg Units.val e1; simpa using this
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn1, hv, Nat.cast_one, sub_self]
    by_cases e2 : hu.unit = -1
    · right; right
      have hv : (n : ZMod l) = -1 := by have := congrArg Units.val e2; simpa using this
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hv, Nat.cast_one, neg_add_cancel]
    have hiff := hD hu.unit e1 e2
    by_cases hc : Counts Φ hu.unit
    · exact absurd ⟨hu, hc⟩ hn.1
    · exact absurd ⟨hu, by tauto⟩ hn.2
  · left
    rw [← ZMod.natCast_eq_zero_iff]
    by_contra h0
    exact hu (isUnit_iff_ne_zero.mpr h0)

/-- A sum of terms each nonpositive or bounded by `c/φ(n)` with `φ` injective into `[1, K]` is at most `c · H_K`. -/
lemma sum_le_harmonic (s : Finset ℕ) (w : ℕ → ℝ) (φ : ℕ → ℕ) (K : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ n ∈ s, w n ≤ 0 ∨ (φ n ∈ Finset.Icc 1 K ∧ w n ≤ c / φ n))
    (hinj : ∀ n ∈ s, ∀ m ∈ s, 0 < w n → 0 < w m → φ n = φ m → n = m) :
    ∑ n ∈ s, w n ≤ c * (harmonic K : ℝ) := by
  set s' := s.filter (fun n => 0 < w n) with hs'
  have h1 : ∑ n ∈ s, w n ≤ ∑ n ∈ s', w n := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n => 0 < w n)]
    have : ∑ n ∈ s.filter (fun n => ¬ 0 < w n), w n ≤ 0 :=
      Finset.sum_nonpos (fun n hn => le_of_not_gt (Finset.mem_filter.mp hn).2)
    linarith
  have hmem : ∀ n ∈ s', φ n ∈ Finset.Icc 1 K ∧ w n ≤ c / φ n := by
    intro n hn
    obtain ⟨hns, hpos⟩ := Finset.mem_filter.mp hn
    rcases h n hns with h0 | h0
    · exact absurd hpos (not_lt.mpr h0)
    · exact h0
  have h2 : ∑ n ∈ s', w n ≤ ∑ n ∈ s', c / (φ n : ℝ) := Finset.sum_le_sum (fun n hn => (hmem n hn).2)
  have hinj' : Set.InjOn φ s' := by
    intro n hn m hm e
    obtain ⟨hns, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hms, hmp⟩ := Finset.mem_filter.mp hm
    exact hinj n hns m hms hnp hmp e
  have h3 : ∑ n ∈ s', c / (φ n : ℝ) = ∑ k ∈ s'.image φ, c / (k : ℝ) := (Finset.sum_image (f := fun k : ℕ => c / (k : ℝ)) hinj').symm
  have h4 : ∑ k ∈ s'.image φ, c / (k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, c / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk; exact (hmem n hn).1)
      (fun k _ _ => div_nonneg hc (Nat.cast_nonneg k))
  have h5 : ∑ k ∈ Finset.Icc 1 K, c / (k : ℝ) = c * (harmonic K : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [div_eq_mul_inv])
  linarith

lemma harmonic_le_log {K : ℕ} {X : ℝ} (hX : 1 ≤ X) (hK : (K : ℝ) ≤ X) :
    (harmonic K : ℝ) ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log K
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0; simp; linarith [Real.log_nonneg hX]
  · have : Real.log K ≤ Real.log X := Real.log_le_log (by exact_mod_cast hpos) hK
    linarith

/-- The prime powers of `l`: `Σ_{n ≤ N, l ∣ n} Λ(n) · a/n ≤ a log l/(l − 1)`. -/
lemma sum_dvd_le (hl : l.Prime) (hl3 : 3 ≤ l) (N : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n), Λ n * (a / n) ≤ a * Real.log l / (l - 1) := by
  have hl2 : 2 ≤ l := hl.two_le
  have hlR : (3 : ℝ) ≤ l := by exact_mod_cast hl3
  set F : ℕ → ℝ := fun n => Λ n * (a / n) with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (div_nonneg ha (Nat.cast_nonneg n))
  have hsub : ((Finset.Icc 1 N).filter (fun n => l ∣ n)).filter (fun n => F n ≠ 0) ⊆
      (Finset.Icc 1 N).image (fun k => l ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hdvd⟩, hne⟩ := hn
    have hΛ : Λ n ≠ 0 := fun h => hne (by simp [hF, h])
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hdvd)
    subst hlp
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, (Nat.lt_pow_self (by omega)).le.trans hnN⟩, rfl⟩
  have hgeo : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / (l : ℝ)) ^ k ≤ (1 / (l : ℝ)) ^ 1 / (1 - 1 / l) :=
    geom_sum_Ico_le_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hlog : 0 ≤ a * Real.log l := mul_nonneg ha (Real.log_nonneg (by linarith))
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n), F n
      = ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => l ∣ n)).filter (fun n => F n ≠ 0), F n :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).image (fun k => l ^ k), F n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hF0 n)
    _ = ∑ k ∈ Finset.Icc 1 N, F (l ^ k) :=
        Finset.sum_image (fun x _ y _ e => Nat.pow_right_injective hl2 e)
    _ = ∑ k ∈ Finset.Ico 1 (N + 1), a * Real.log l * (1 / (l : ℝ)) ^ k := by
        rw [Finset.Ico_add_one_right_eq_Icc]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp only [hF]
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk1, ArithmeticFunction.vonMangoldt_apply_prime hl]
        push_cast
        rw [one_div, inv_pow]
        field_simp
    _ = a * Real.log l * ∑ k ∈ Finset.Ico 1 (N + 1), (1 / (l : ℝ)) ^ k := by rw [Finset.mul_sum]
    _ ≤ a * Real.log l * ((1 / (l : ℝ)) ^ 1 / (1 - 1 / l)) := mul_le_mul_of_nonneg_left hgeo hlog
    _ = a * Real.log l / (l - 1) := by
        have h1 : (l : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (l : ℝ) ≠ 0 := by linarith
        field_simp

/-- The class `1`: `Σ_{n ≤ N, l ∣ n − 1} Λ(n) · a/n ≤ (a log X / l)(1 + log X)` for `N ≤ X`, `X ≥ 1`. -/
lemma sum_dvd_sub_one_le (hl : 2 ≤ l) (N : ℕ) (a X : ℝ) (ha : 0 ≤ a) (hX : 1 ≤ X) (hN : (N : ℝ) ≤ X) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n - 1), Λ n * (a / n)
      ≤ a * Real.log X / l * (1 + Real.log X) := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlR : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  refine (sum_le_harmonic _ _ (fun n => (n - 1) / l) (N / l) (a * Real.log X / l) (by positivity) ?_ ?_).trans ?_
  · intro n hn
    obtain ⟨hnI, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    by_cases h1 : n = 1
    · left; subst h1; simp
    right
    obtain ⟨k, hk⟩ := hd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    have hφ : (n - 1) / l = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hφ]
    refine ⟨Finset.mem_Icc.mpr ⟨hk1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
    · have hΛ : Λ n ≤ Real.log X := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) ((Nat.cast_le.mpr hnN).trans hN))
      have hlk : (l : ℝ) * k ≤ n := by
        have : l * k ≤ n := by omega
        exact_mod_cast this
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      calc Λ n * (a / n) ≤ Real.log X * (a / (l * k)) :=
            mul_le_mul hΛ (div_le_div_of_nonneg_left ha (by positivity) hlk)
              (div_nonneg ha (Nat.cast_nonneg n)) hlog
        _ = a * Real.log X / l / k := by field_simp
  · intro n hn m hm _ _ e
    obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
    have hn1 := (Finset.mem_Icc.mp hnI).1
    have hm1 := (Finset.mem_Icc.mp hmI).1
    have : n - 1 = m - 1 := by
      rw [← Nat.div_mul_cancel hdn, ← Nat.div_mul_cancel hdm, e]
    omega
  · exact mul_le_mul_of_nonneg_left (harmonic_le_log hX ((Nat.cast_le.mpr (Nat.div_le_self N l)).trans hN))
      (by positivity)

/-- The class `−1`: `Σ_{n ≤ N, l ∣ n + 1} Λ(n) · a/n ≤ (2a log X / l)(1 + log X)` for `N ≤ X`, `X ≥ 1`. -/
lemma sum_dvd_add_one_le (hl : 2 ≤ l) (N : ℕ) (a X : ℝ) (ha : 0 ≤ a) (hX : 1 ≤ X) (hN : (N : ℝ) ≤ X) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n + 1), Λ n * (a / n)
      ≤ 2 * a * Real.log X / l * (1 + Real.log X) := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlR : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hK : (N + 1) / l ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; exact (Nat.div_eq_of_lt (by omega)).le
    · exact Nat.div_le_of_le_mul (by nlinarith)
  refine (sum_le_harmonic _ _ (fun n => (n + 1) / l) ((N + 1) / l) (2 * a * Real.log X / l) (by positivity)
    ?_ ?_).trans ?_
  · intro n hn
    obtain ⟨hnI, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
    right
    obtain ⟨k, hk⟩ := hd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    have hφ : (n + 1) / l = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hφ]
    refine ⟨Finset.mem_Icc.mpr ⟨hk1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
    · have hΛ : Λ n ≤ Real.log X := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) ((Nat.cast_le.mpr hnN).trans hN))
      have hlk : (l : ℝ) * k ≤ 2 * n := by
        have : l * k ≤ 2 * n := by omega
        exact_mod_cast this
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfrac : a / n ≤ 2 * a / (l * k) := by
        rw [div_le_div_iff₀ hn0 (by positivity)]
        nlinarith
      calc Λ n * (a / n) ≤ Real.log X * (2 * a / (l * k)) :=
            mul_le_mul hΛ hfrac (div_nonneg ha (Nat.cast_nonneg n)) hlog
        _ = 2 * a * Real.log X / l / k := by field_simp
  · intro n hn m hm _ _ e
    obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
    have : n + 1 = m + 1 := by
      rw [← Nat.div_mul_cancel hdn, ← Nat.div_mul_cancel hdm, e]
    omega
  · exact mul_le_mul_of_nonneg_left (harmonic_le_log hX ((Nat.cast_le.mpr hK).trans hN)) (by positivity)

/-- **The remainder is small.** For a prime `l ≥ 3`, a CM type `Φ` and `0 < b ≤ a`, the remainder of the forced sum
is at most `3a/l · log(a/b)(1 + log(a/b)) + a log l/(l − 1)`. On the proof path it says the two class sums capture
the Riesz sum up to `O((a/l) log²(a/b) + a log l / l)`: with `l` near `√x · log² x` the class-sum door's input is the
`GzDoor` input up to `O(√x)`. -/
theorem restSum_le (hl : l.Prime) (hl3 : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) (a b : ℝ)
    (hb : 0 < b) (hba : b ≤ a) :
    restSum l Φ a b ≤ 3 * a / l * Real.log (a / b) * (1 + Real.log (a / b)) + a * Real.log l / (l - 1) := by
  have hX : 1 ≤ a / b := (one_le_div hb).mpr hba
  have ha : 0 ≤ a := by linarith
  have hN : (⌊a / b⌋₊ : ℝ) ≤ a / b := Nat.floor_le (by linarith)
  set N := ⌊a / b⌋₊ with hNdef
  set g : ℕ → ℝ := fun n => Λ n * (a / n) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (div_nonneg ha (Nat.cast_nonneg n))
  have hA := sum_dvd_le hl hl3 N a ha
  have hB := sum_dvd_sub_one_le (l := l) (by omega) N a (a / b) ha hX hN
  have hC := sum_dvd_add_one_le (l := l) (by omega) N a (a / b) ha hX hN
  have key : restSum l Φ a b ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n), g n
      + ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n - 1), g n
      + ∑ n ∈ (Finset.Icc 1 N).filter (fun n => l ∣ n + 1), g n := by
    unfold restSum
    rw [← hNdef, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hle : Λ n * (a / n - b) ≤ g n := by
      simp only [hg]
      exact mul_le_mul_of_nonneg_left (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    have h1 : 0 ≤ (if l ∣ n then g n else 0) := by split_ifs <;> simp [hg0]
    have h2 : 0 ≤ (if l ∣ n - 1 then g n else 0) := by split_ifs <;> simp [hg0]
    have h3 : 0 ≤ (if l ∣ n + 1 then g n else 0) := by split_ifs <;> simp [hg0]
    by_cases hr : ¬CountedBy Φ n ∧ ¬CountedBy (dualType Φ) n
    · rw [if_pos hr]
      rcases rest_cases hl hl3 Φ hΦ hr with hd | hd | hd
      · rw [if_pos hd]; linarith
      · rw [if_pos (hd hn1)]; linarith
      · rw [if_pos hd]; linarith
    · rw [if_neg hr]; linarith
  have : 3 * a / l * Real.log (a / b) * (1 + Real.log (a / b))
      = a * Real.log (a / b) / l * (1 + Real.log (a / b)) + 2 * a * Real.log (a / b) / l * (1 + Real.log (a / b)) := by
    ring
  linarith

/-- **The forced sum (both halves).** For a prime `l ≥ 3`, a CM type `Φ ∋ 1` and `0 < b ≤ a`, the remainder
`R = b · Sz(a/b) − (class sum of Φ + class sum of Φ*)` satisfies `0 ≤ R ≤ 3a/l · log(a/b)(1 + log(a/b)) + a log l/(l − 1)`.
On the proof path it is the alpo.ge engine's `ForcedSumCM`, ours. -/
theorem forcedSumCM (hl : l.Prime) (hl3 : 3 ≤ l) (Φ : Finset (ZMod l)ˣ) (hΦ : IsCMType Φ) (h1 : 1 ∈ Φ)
    (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    0 ≤ b * Sz (a / b) - (classSum l Φ a b + classSum l (dualType Φ) a b) ∧
      b * Sz (a / b) - (classSum l Φ a b + classSum l (dualType Φ) a b)
        ≤ 3 * a / l * Real.log (a / b) * (1 + Real.log (a / b)) + a * Real.log l / (l - 1) := by
  have he := mul_Sz_div_eq hl3 Φ hΦ h1 a b hb
  have hle := classSum_add_le hl3 Φ hΦ h1 a b hb
  have hr := restSum_le hl hl3 Φ hΦ a b hb hba
  constructor <;> linarith

end RH.ForcedSums

#print axioms RH.ForcedSums.restSum_le
#print axioms RH.ForcedSums.forcedSumCM
#print axioms RH.ForcedSums.twoTypes
#print axioms RH.ForcedSums.classSum_add_le
#print axioms RH.ForcedSums.forcedSumIdentity
#print axioms RH.ForcedSums.riemannHypothesis_of_classSum_lower
