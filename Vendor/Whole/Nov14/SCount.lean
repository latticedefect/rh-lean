-- VENDORED from intake/raw/plans_2026-11-14/s_count/SCount.lean@00f1a544 (whole file, sealed as it is; source sha256 46e6bfb32feb7ceafec86f9820f80705a12ddf3579564a03c6c9ae2737415984): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The generator count of Connes–Consani's Riemann–Roch for `Spec ℤ` (2022 over `𝕊[±1]`, 2023 over `𝕊`),
-- stated as the two papers state it for `H⁰`, with the counting lower bounds and the papers' tables of generating sets.
import Mathlib

set_option autoImplicit false

namespace RH.SCount

open Finset

/-! ### Over `𝕊`: sums of subsets (Connes–Consani 2023, Lemma 3.1) -/

/-- `G` generates the `𝕊`-module of the interval `[−m, m] ∩ ℤ`: `G` lies in the interval and every `j` of it is the sum
of a subset `Z` of `G` all of whose partial sums stay in the interval (2023, Lemma 3.1). -/
def GenS (G : Finset ℤ) (m : ℕ) : Prop :=
  G ⊆ Icc (-(m : ℤ)) m ∧
    ∀ j ∈ Icc (-(m : ℤ)) m, ∃ Z ∈ G.powerset, Z.sum id = j ∧ ∀ Z' ∈ Z.powerset, Z'.sum id ∈ Icc (-(m : ℤ)) m

noncomputable instance (G : Finset ℤ) (m : ℕ) : Decidable (GenS G m) := by unfold GenS; infer_instance

/-- The counting inequality (2023, (3.1)): a generating set of `[−m, m] ∩ ℤ` has `2m + 1 ≤ 2^{#G}`.
Proof path: the count is at least the base-2 logarithm of the number of sections. -/
theorem GenS.two_pow_card {G : Finset ℤ} {m : ℕ} (h : GenS G m) : 2 * m + 1 ≤ 2 ^ G.card := by
  have hsub : Icc (-(m : ℤ)) m ⊆ G.powerset.image (fun Z => Z.sum id) := by
    intro j hj
    obtain ⟨Z, hZ, hsum, -⟩ := h.2 j hj
    exact mem_image.mpr ⟨Z, hZ, hsum⟩
  have h1 := card_le_card hsub
  have h2 : (G.powerset.image (fun Z => Z.sum id)).card ≤ 2 ^ G.card := by
    rw [← card_powerset]; exact card_image_le
  have h3 : (Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
    rw [Int.card_Icc]; omega
  omega

/-- The lower bound of 2023, Lemma 3.2 (ii): for `2^{n−1} ≤ a` a generating set of `[−a, a] ∩ ℤ` has at least `n + 1`
elements. Proof path: `dim_𝕊 H⁰(D) ≥ ⌈deg₂ D⌉ + 1`, the half of Theorem 3.3 that is a count. -/
theorem GenS.succ_le_card {G : Finset ℤ} {a n : ℕ} (h : GenS G a) (hn : 1 ≤ n) (ha : 2 ^ (n - 1) ≤ a) :
    n + 1 ≤ G.card := by
  by_contra hlt
  have h1 := h.two_pow_card
  have h2 : 2 ^ G.card ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ, mul_comm]
  omega

/-! ### Over `𝕊[±1]`: signed sums (Connes–Consani 2022, section 3) -/

/-- `F` generates the `𝕊[±1]`-module `‖Hℤ‖_n`: `F` lies in `[−n, n]` and every `x` of the interval is `Σ α_j j` with
`α_j ∈ {−1, 0, 1}` and `Σ |α_j j| ≤ n` (2022, section 3). -/
def GenPM (F : Finset ℤ) (n : ℕ) : Prop :=
  F ⊆ Icc (-(n : ℤ)) n ∧
    ∀ x ∈ Icc (-(n : ℤ)) n, ∃ f ∈ F.pi (fun _ => ({-1, 0, 1} : Finset ℤ)),
      (∑ j ∈ F.attach, f j.1 j.2 * j.1) = x ∧ (∑ j ∈ F.attach, |f j.1 j.2 * j.1|) ≤ n

noncomputable instance (F : Finset ℤ) (n : ℕ) : Decidable (GenPM F n) := by unfold GenPM; infer_instance

/-- The counting inequality of 2022, Proposition 3.3 (i): a generating set of `‖Hℤ‖_n` has `2n + 1 ≤ 3^{#F}`.
Proof path: the count over `𝕊[±1]` is at least the base-3 logarithm of the number of sections. -/
theorem GenPM.three_pow_card {F : Finset ℤ} {n : ℕ} (h : GenPM F n) : 2 * n + 1 ≤ 3 ^ F.card := by
  have hsub : Icc (-(n : ℤ)) n ⊆
      (F.pi (fun _ => ({-1, 0, 1} : Finset ℤ))).image (fun f => ∑ j ∈ F.attach, f j.1 j.2 * j.1) := by
    intro x hx
    obtain ⟨f, hf, hsum, -⟩ := h.2 x hx
    exact mem_image.mpr ⟨f, hf, hsum⟩
  have h1 := card_le_card hsub
  have h2 : ((F.pi (fun _ => ({-1, 0, 1} : Finset ℤ))).image
      (fun f => ∑ j ∈ F.attach, f j.1 j.2 * j.1)).card ≤ 3 ^ F.card := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [card_pi, prod_const]; rfl
  have h3 : (Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  omega

/-! ### The papers' tables -/

/-- 2023, section 3 and the proof of Lemma 3.2: the generating sets listed for `a = 1, …, 15`, each of the minimal
cardinality `n + 1` with `2^{n−1} ≤ a < 2^n`. -/
theorem table_2023 :
    GenS {-1, 1} 1 ∧ GenS {-2, 1, 2} 2 ∧ GenS {-3, 1, 2} 3 ∧ GenS {-3, -1, 1, 3} 4 ∧ GenS {-4, -1, 2, 3} 5 ∧
    GenS {-6, 1, 2, 3} 6 ∧ GenS {-7, 1, 2, 4} 7 ∧ GenS {-7, -1, 1, 2, 5} 8 ∧ GenS {-8, -1, 1, 3, 5} 9 ∧
    GenS {-10, 1, 2, 3, 4} 10 ∧ GenS {-11, 1, 2, 3, 5} 11 ∧ GenS {-12, 1, 2, 3, 6} 12 ∧
    GenS {-13, 1, 2, 3, 7} 13 ∧ GenS {-14, 1, 2, 4, 7} 14 ∧ GenS {-15, 1, 2, 4, 8} 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 2022, Lemma 3.1 at `k = 1, 2, 3`: the powers of 3 generate `‖Hℤ‖_n` for `n = (3^k − 1)/2 = 1, 4, 13`. -/
theorem lemma_3_1_2022 : GenPM {1} 1 ∧ GenPM {1, 3} 4 ∧ GenPM {1, 3, 9} 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- No two elements generate `[−2, 2] ∩ ℤ` over `𝕊` (2023: "the value `a = 2` requires 3 generators"). -/
theorem two_needs_three (G : Finset ℤ) (h : GenS G 2) : 3 ≤ G.card :=
  h.succ_le_card (n := 2) (by norm_num) (by norm_num)

end RH.SCount

#print axioms RH.SCount.GenS.two_pow_card
#print axioms RH.SCount.GenS.succ_le_card
#print axioms RH.SCount.GenPM.three_pow_card
#print axioms RH.SCount.table_2023
#print axioms RH.SCount.lemma_3_1_2022
#print axioms RH.SCount.two_needs_three
