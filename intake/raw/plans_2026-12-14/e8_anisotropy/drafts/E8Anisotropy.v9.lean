import Mathlib
import Vendor.Dec12.Designs
import Vendor.Whole.Nov17.LeechLock

/-!
# E8's first break of round symmetry is Ramanujan's `τ`

Let `S_n` be the vectors of `E8` of norm `x·x = 2n` (`e8Shell n`; in doubled coordinates `y = 2x`, `e8ShellDbl n`, the
`y ∈ ℤ⁸` with coordinates all even or all odd, `∑ yᵢ ≡ 0 (mod 4)` and `∑ yᵢ² = 8n`: `mem_e8ShellDbl`, `mem_e8Shell`).
`E8`'s roots are a spherical 7-design, so the first moment that can differ from the round sphere's is the eighth. On
the sphere of `ℝ⁸`, `E[x₁⁸] = 7!!/(8·10·12·14) = 1/128` (`sphereMoment_eight_eight`), so the round value of
`∑_{S_n} x₁⁸` is `|S_n| (2n)⁴/128 = |S_n| n⁴/8`. The degree-8 defect `D(n)` (`defect8`, the `k = 8` case of
`RH.GluedGenus.IsDesign`) is the difference. Here, for `n = 1, 2, 3`:

  `D(n) = −(3/2) τ(n)`  (`e8_defect_eq_tau`),

with `τ` the `q`-coefficients of Mathlib's discriminant form `Δ` (`RH.LeechLock.tau`): `D = −3/2, 36, −378`
(`e8_defect_one`, `e8_defect_two`, `e8_defect_three`) on `|S_n| = 240, 2160, 6720` vectors (`e8ShellDbl_card_*`).
Each shell is therefore not a spherical 8-design (`e8Shell_not_isDesign_eight`). The first shell is the root system
`RH.GluedGenus.e8Roots` (`e8Shell_one`).

The shells are enumerated coordinate by coordinate (`parShell`): the first coordinate `a` runs over `a² ≤ N`, the rest
over the vectors of norm `N − a²`. Membership is proved for every norm (`mem_parShell`, `mem_dblShell`), so each Finset
is exactly the set of lattice vectors of that norm; the counts are the same recursion on numbers (`shellCount`,
`card_parShell`), and the moments are split by the first coordinate (`sum_pow_parShell_succ`), so the kernel evaluates
counts only, never a vector.

One rung down, in rank 16 (`InE8E8Dbl`, `InD16PlusDbl`): the roots of `E8 ⊕ E8` and of `D16⁺` (480 each, Milnor's
isospectral pair) have degree-4 defects `16` and `40` along `e₁`, both multiples of `τ(1)`; neither is a 4-design and
the two are told apart in degree 4 (`milnor_pair_degree_four`).

Why it is on the shtuka route: the defect of a shell is the `q`-coefficient of a harmonic theta series of weight
`(rank)/2 + (degree)`, here 12 in both rungs, which is a cusp form and so a multiple of `Δ`; the identities above are its
first coefficients, measured on the lattices themselves.
-/

set_option autoImplicit false
-- One kernel count at a time (the shell counts are the heavy part of this file).
set_option Elab.async false

namespace RH.E8Anisotropy

open Finset RH.GluedGenus

/-! ## Integer vectors of a given norm, coordinate by coordinate -/

/-- Prepending a coordinate, as an embedding. -/
def consEmb {k : ℕ} (a : ℤ) : (Fin k → ℤ) ↪ (Fin (k + 1) → ℤ) :=
  ⟨fun t => Fin.cons a t, Fin.cons_right_injective (α := fun _ => ℤ) a⟩

/-- The integers `−B, …, B`, without going through an order instance on `ℤ` (so the enumeration stays computable). -/
def coordRange (B : ℕ) : Finset ℤ :=
  (range (2 * B + 1)).map ⟨fun i : ℕ => (i : ℤ) - B, fun i j h => by simpa using h⟩

theorem mem_coordRange {B : ℕ} {a : ℤ} : a ∈ coordRange B ↔ -(B : ℤ) ≤ a ∧ a ≤ B := by
  rw [coordRange, mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    show -(B : ℤ) ≤ (i : ℤ) - B ∧ (i : ℤ) - B ≤ B
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(a + B).toNat, ?_, ?_⟩
    · rw [mem_range]; omega
    · show ((a + B).toNat : ℤ) - B = a
      omega

/-- The candidates for one coordinate: `|a| ≤ B`, `a ≡ r (mod 2)`, `a² ≤ N`. -/
def cands (r : ℤ) (B : ℕ) (N : ℤ) : Finset ℤ := (coordRange B).filter fun a => a % 2 = r ∧ a ^ 2 ≤ N

theorem mem_cands {r : ℤ} {B : ℕ} {N a : ℤ} :
    a ∈ cands r B N ↔ (a % 2 = r ∧ -(B : ℤ) ≤ a ∧ a ≤ B) ∧ a ^ 2 ≤ N := by
  rw [cands, mem_filter, mem_coordRange]
  tauto

/-- Vectors with different first coordinates are different. -/
theorem consEmb_pairwiseDisjoint {k : ℕ} (s : Finset ℤ) (F : ℤ → Finset (Fin k → ℤ)) :
    (s : Set ℤ).PairwiseDisjoint fun a => (F a).map (consEmb a) := by
  intro a _ b _ hab
  refine disjoint_left.2 fun x hxa hxb => ?_
  obtain ⟨u, -, rfl⟩ := mem_map.1 hxa
  obtain ⟨v, -, hv⟩ := mem_map.1 hxb
  exact hab (by simpa [consEmb] using (congrFun hv 0).symm)

/-- All `x : Fin k → ℤ` with every coordinate `≡ r (mod 2)` and in `[−B, B]`, `∑ xᵢ² = N` and `∑ xᵢ ≡ S (mod 4)`,
built coordinate by coordinate: the first coordinate `a` runs over the candidates, the rest over the vectors of norm
`N − a²` and sum `≡ S − a`. -/
def parShell (r : ℤ) (B : ℕ) : (k : ℕ) → ℤ → ℤ → Finset (Fin k → ℤ)
  | 0, N, S => if N = 0 ∧ S % 4 = 0 then {0} else ∅
  | k + 1, N, S => (cands r B N).disjiUnion
      (fun a => (parShell r B k (N - a ^ 2) (S - a)).map (consEmb a))
      (consEmb_pairwiseDisjoint _ fun a => parShell r B k (N - a ^ 2) (S - a))

theorem mem_parShell (r : ℤ) (B : ℕ) : ∀ (k : ℕ) (N S : ℤ) (x : Fin k → ℤ),
    x ∈ parShell r B k N S ↔
      (∀ i, x i % 2 = r ∧ -(B : ℤ) ≤ x i ∧ x i ≤ B) ∧ ∑ i, x i ^ 2 = N ∧ (∑ i, x i - S) % 4 = 0
  | 0, N, S, x => by
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    by_cases h : N = 0 ∧ S % 4 = 0
    · rw [parShell, if_pos h]
      simp only [mem_singleton, true_iff, IsEmpty.forall_iff, Finset.univ_eq_empty, sum_empty, true_and]
      omega
    · rw [parShell, if_neg h]
      simp only [Finset.notMem_empty, false_iff, IsEmpty.forall_iff, Finset.univ_eq_empty, sum_empty, true_and]
      omega
  | k + 1, N, S, x => by
    rw [parShell, mem_disjiUnion]
    constructor
    · rintro ⟨a, ha, hx⟩
      rw [mem_cands] at ha
      obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
      rw [mem_parShell r B k] at ht
      simp only [consEmb, Function.Embedding.coeFn_mk, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.sum_univ_succ]
      have h4 := ht.2.2
      exact ⟨⟨ha.1, ht.1⟩, by linarith [ht.2.1], by omega⟩
    · rintro ⟨hr, hs, h4⟩
      rw [Fin.sum_univ_succ] at hs h4
      have h0 : 0 ≤ ∑ i : Fin k, x i.succ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      have hN : x 0 ^ 2 ≤ N := by linarith
      refine ⟨x 0, mem_cands.2 ⟨hr 0, hN⟩, ?_⟩
      rw [mem_map]
      refine ⟨Fin.tail x, (mem_parShell r B k _ _ _).2 ⟨fun i => hr _, ?_, ?_⟩, ?_⟩
      · simp only [Fin.tail]
        linarith
      · simp only [Fin.tail]
        omega
      · simp [consEmb, Fin.cons_self_tail]

/-- The number of vectors in `parShell`, by the same recursion (what the kernel evaluates). -/
def shellCount (r : ℤ) (B : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0, N, S => if N = 0 ∧ S % 4 = 0 then 1 else 0
  | k + 1, N, S => ∑ a ∈ cands r B N, shellCount r B k (N - a ^ 2) (S - a)

theorem card_parShell (r : ℤ) (B : ℕ) : ∀ (k : ℕ) (N S : ℤ), (parShell r B k N S).card = shellCount r B k N S
  | 0, N, S => by
    rw [parShell, shellCount]
    split_ifs <;> simp
  | k + 1, N, S => by
    rw [parShell, shellCount, card_disjiUnion]
    exact sum_congr rfl fun a _ => by rw [card_map, card_parShell]

/-- A moment of the first coordinate over `parShell`, by the first coordinate. -/
theorem sum_pow_parShell_succ (r : ℤ) (B k m : ℕ) (N S : ℤ) :
    ∑ y ∈ parShell r B (k + 1) N S, y 0 ^ m =
      ∑ a ∈ cands r B N, (shellCount r B k (N - a ^ 2) (S - a) : ℤ) * a ^ m := by
  rw [parShell, sum_disjiUnion]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_map, ← card_parShell]
  simp only [consEmb, Function.Embedding.coeFn_mk, Fin.cons_zero, sum_const, nsmul_eq_mul]

/-- A vector of norm at most `B²` has its coordinates in `[−B, B]`. -/
theorem coord_bound {k : ℕ} (x : Fin k → ℤ) (B : ℕ) (h : ∑ i, x i ^ 2 ≤ (B : ℤ) ^ 2) (i : Fin k) :
    -(B : ℤ) ≤ x i ∧ x i ≤ B :=
  abs_le_of_sq_le_sq' ((single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans h) (Nat.cast_nonneg B)

/-- The doubled vectors `y = 2v` of norm `∑ yᵢ² = N` of the lattice `D_{k+1}⁺` (`k + 1 ≡ 0 mod 8`), coordinates in
`[−B, B]`: coordinates all even or all odd, `∑ yᵢ ≡ 0 (mod 4)`. -/
def dblShell (k B : ℕ) (N : ℤ) : Finset (Fin (k + 1) → ℤ) :=
  (parShell 0 B (k + 1) N 0).disjUnion (parShell 1 B (k + 1) N 0) (disjoint_left.2 fun x h0 h1 => by
    have a := ((mem_parShell 0 B _ _ _ x).1 h0).1 0
    have b := ((mem_parShell 1 B _ _ _ x).1 h1).1 0
    omega)

theorem mem_dblShell (k B : ℕ) (N : ℤ) (hB : N ≤ (B : ℤ) ^ 2) (x : Fin (k + 1) → ℤ) :
    x ∈ dblShell k B N ↔ ((∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0) ∧ ∑ i, x i ^ 2 = N := by
  rw [dblShell, mem_disjUnion, mem_parShell, mem_parShell, sub_zero]
  constructor
  · rintro (h | h)
    · exact ⟨⟨fun i => by rw [(h.1 i).1, (h.1 0).1], h.2.2⟩, h.2.1⟩
    · exact ⟨⟨fun i => by rw [(h.1 i).1, (h.1 0).1], h.2.2⟩, h.2.1⟩
  · rintro ⟨⟨hp, h4⟩, hs⟩
    have hb := coord_bound x B (hs.le.trans hB)
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · exact Or.inl ⟨fun i => ⟨(hp i).trans h0, hb i⟩, hs, h4⟩
    · exact Or.inr ⟨fun i => ⟨(hp i).trans h0, hb i⟩, hs, h4⟩

/-! ## The E8 shells -/

/-- The E8 vectors of norm `2n`, doubled: `y ∈ ℤ⁸` with `InE8Dbl y` and `∑ yᵢ² = 8n`. -/
def e8ShellDbl (n : ℕ) : Finset (Fin 8 → ℤ) := dblShell 7 (n + 2) (8 * n)

theorem mem_e8ShellDbl (n : ℕ) (y : Fin 8 → ℤ) : y ∈ e8ShellDbl n ↔ InE8Dbl y ∧ ∑ i, y i ^ 2 = 8 * n :=
  mem_dblShell 7 (n + 2) _ (by push_cast; nlinarith [sq_nonneg ((n : ℤ) - 2)]) y

theorem e8ShellDbl_card_one : (e8ShellDbl 1).card = 240 := by
  rw [e8ShellDbl, dblShell, card_disjUnion, card_parShell, card_parShell]
  decide +kernel

theorem e8ShellDbl_card_two : (e8ShellDbl 2).card = 2160 := by
  rw [e8ShellDbl, dblShell, card_disjUnion, card_parShell, card_parShell]
  decide +kernel

/-! Shell 3 by its first coordinate `a`: the number of doubled vectors with `y₁ = a` is
`shellCount r 5 7 (24 − a²) (−a)`, one kernel count per value of `a`. -/

theorem cands_three_even : cands 0 5 24 = {-4, -2, 0, 2, 4} := by decide +kernel

theorem cands_three_odd : cands 1 5 24 = {-3, -1, 1, 3} := by decide +kernel

theorem e8_fiber_three_m4 : shellCount 0 5 7 8 4 = 84 := by decide +kernel
theorem e8_fiber_three_m2 : shellCount 0 5 7 20 2 = 840 := by decide +kernel
theorem e8_fiber_three_0 : shellCount 0 5 7 24 0 = 1288 := by decide +kernel
theorem e8_fiber_three_2 : shellCount 0 5 7 20 (-2) = 840 := by decide +kernel
theorem e8_fiber_three_4 : shellCount 0 5 7 8 (-4) = 84 := by decide +kernel
theorem e8_fiber_three_m3 : shellCount 1 5 7 15 3 = 448 := by decide +kernel
theorem e8_fiber_three_m1 : shellCount 1 5 7 23 1 = 1344 := by decide +kernel
theorem e8_fiber_three_1 : shellCount 1 5 7 23 (-1) = 1344 := by decide +kernel
theorem e8_fiber_three_3 : shellCount 1 5 7 15 (-3) = 448 := by decide +kernel

theorem e8ShellDbl_card_three : (e8ShellDbl 3).card = 6720 := by
  rw [e8ShellDbl, dblShell, card_disjUnion, card_parShell, card_parShell, shellCount, shellCount]
  norm_num [cands_three_even, cands_three_odd, e8_fiber_three_m4, e8_fiber_three_m2, e8_fiber_three_0,
    e8_fiber_three_2, e8_fiber_three_4, e8_fiber_three_m3, e8_fiber_three_m1, e8_fiber_three_1, e8_fiber_three_3]

theorem e8ShellDbl_moment_one : ∑ y ∈ e8ShellDbl 1, y 0 ^ 8 = 7296 := by
  rw [e8ShellDbl, dblShell, sum_disjUnion, sum_pow_parShell_succ, sum_pow_parShell_succ]
  decide +kernel

theorem e8ShellDbl_moment_two : ∑ y ∈ e8ShellDbl 2, y 0 ^ 8 = 1115136 := by
  rw [e8ShellDbl, dblShell, sum_disjUnion, sum_pow_parShell_succ, sum_pow_parShell_succ]
  decide +kernel

theorem e8ShellDbl_moment_three : ∑ y ∈ e8ShellDbl 3, y 0 ^ 8 = 17321472 := by
  rw [e8ShellDbl, dblShell, sum_disjUnion, sum_pow_parShell_succ, sum_pow_parShell_succ]
  norm_num [cands_three_even, cands_three_odd, e8_fiber_three_m4, e8_fiber_three_m2, e8_fiber_three_0,
    e8_fiber_three_2, e8_fiber_three_4, e8_fiber_three_m3, e8_fiber_three_m1, e8_fiber_three_1, e8_fiber_three_3]

/-- The first shell is the root system `e8RootsDbl` of `RH.GluedGenus`: a doubled vector of norm 8 has coordinates in
`{−2, 0, 2}` (all even) or `{−1, 1}` (all odd). -/
theorem e8ShellDbl_one : e8ShellDbl 1 = e8RootsDbl := by
  ext x
  rw [mem_e8ShellDbl, e8RootsDbl, mem_union, mem_filter, mem_filter, Fintype.mem_piFinset,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨hx, hs⟩
    have hs' : ∑ i, x i ^ 2 = 8 := by simpa using hs
    have hb : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := fun i => by
      have := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
      constructor <;> nlinarith
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · refine Or.inl ⟨fun i => ?_, hx, hs'⟩
      have := hx.1 i
      have := hb i
      simp only [mem_insert, mem_singleton]
      omega
    · refine Or.inr ⟨fun i => ?_, hx, hs'⟩
      have := hx.1 i
      have := hb i
      simp only [mem_insert, mem_singleton]
      omega
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact ⟨h.1, by simpa using h.2⟩

/-- `v ∈ ℚ⁸` is in `E8`: it is half of a doubled vector `y` with `InE8Dbl y` (so `v ∈ ℤ⁸ ∪ (ℤ + ½)⁸` with even
coordinate sum). -/
def IsE8 (v : Fin 8 → ℚ) : Prop := ∃ y, InE8Dbl y ∧ halve y = v

/-- The E8 shell `S_n`: the vectors of `E8` of norm `v·v = 2n`. -/
def e8Shell (n : ℕ) : Finset (Fin 8 → ℚ) := (e8ShellDbl n).image halve

theorem mem_e8Shell (n : ℕ) (v : Fin 8 → ℚ) : v ∈ e8Shell n ↔ IsE8 v ∧ v ⬝ᵥ v = 2 * n := by
  constructor
  · intro hv
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    rw [mem_e8ShellDbl] at hy
    refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
    have h : (∑ i, y i * y i) = 8 * (n : ℤ) := by simpa [sq] using hy.2
    rw [halve_dot_vendored, h]
    push_cast
    ring
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    refine mem_image.2 ⟨y, (mem_e8ShellDbl n y).2 ⟨hy, ?_⟩, rfl⟩
    rw [halve_dot_vendored] at hn
    have h : ((∑ i, y i * y i : ℤ) : ℚ) = ((8 * n : ℤ) : ℚ) := by
      push_cast at hn ⊢
      linarith
    simpa [sq] using Int.cast_inj.1 h

theorem e8Shell_card (n : ℕ) : (e8Shell n).card = (e8ShellDbl n).card :=
  card_image_of_injective _ halve_injective_vendored

theorem e8Shell_one : e8Shell 1 = e8Roots := by rw [e8Shell, e8ShellDbl_one, e8Roots]

/-- The degree-8 moment along `e₁` of a shell, from the doubled vectors: `∑ x₁⁸ = (∑ y₁⁸)/256`. -/
theorem e8Shell_moment (n : ℕ) :
    ∑ x ∈ e8Shell n, (x ⬝ᵥ Pi.single 0 1) ^ 8 = ((∑ y ∈ e8ShellDbl n, y 0 ^ 8 : ℤ) : ℚ) / 256 := by
  rw [e8Shell, sum_image fun a _ b _ h => halve_injective_vendored h, Int.cast_sum, sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [dotProduct_single, mul_one, halve, div_pow, Int.cast_pow]
  norm_num

/-! ## The degree-8 defect -/

/-- The degree-8 departure of `X` (vectors of squared norm `r2`) from the round sphere along `u`: the moment
`∑ (x·u)⁸` minus the sphere's value, the `k = 8` case of `IsDesign`. -/
def defect8 (r2 : ℚ) (X : Finset (Fin 8 → ℚ)) (u : Fin 8 → ℚ) : ℚ :=
  ∑ x ∈ X, (x ⬝ᵥ u) ^ 8 - sphereMoment 8 8 * X.card * r2 ^ (8 / 2) * (u ⬝ᵥ u) ^ (8 / 2)

/-- On the round sphere of `ℝ⁸`, `E[x₁⁸] = 7!!/(8·10·12·14) = 1/128`. -/
theorem sphereMoment_eight_eight : sphereMoment 8 8 = 1 / 128 := by
  norm_num [sphereMoment, prod_range_succ]

/-- A design of strength at least 8 has no degree-8 defect in any direction. -/
theorem defect8_eq_zero_of_isDesign {t : ℕ} (ht : 8 ≤ t) {r2 : ℚ} {X : Finset (Fin 8 → ℚ)} (h : IsDesign t r2 X)
    (u : Fin 8 → ℚ) : defect8 r2 X u = 0 := by
  rw [defect8, h 8 ht u, sub_self]

/-- The defect of the shell `S_n` along `e₁`: `D(n) = ∑ x₁⁸ − |S_n| n⁴/8`, the round value being
`|S_n| (2n)⁴/128`. -/
theorem e8_defect (n : ℕ) : defect8 (2 * n) (e8Shell n) (Pi.single 0 1) =
    ((∑ y ∈ e8ShellDbl n, y 0 ^ 8 : ℤ) : ℚ) / 256 - (e8ShellDbl n).card * n ^ 4 / 8 := by
  rw [defect8, e8Shell_moment, e8Shell_card, sphereMoment_eight_eight]
  simp only [dotProduct_single, Pi.single_eq_same, mul_one]
  ring

theorem e8_defect_one : defect8 2 (e8Shell 1) (Pi.single 0 1) = -3 / 2 := by
  have h := e8_defect 1
  rw [e8ShellDbl_moment_one, e8ShellDbl_card_one] at h
  norm_num at h
  rw [h]
  norm_num

theorem e8_defect_two : defect8 4 (e8Shell 2) (Pi.single 0 1) = 36 := by
  have h := e8_defect 2
  rw [e8ShellDbl_moment_two, e8ShellDbl_card_two] at h
  norm_num at h
  rw [h]

theorem e8_defect_three : defect8 6 (e8Shell 3) (Pi.single 0 1) = -378 := by
  have h := e8_defect 3
  rw [e8ShellDbl_moment_three, e8ShellDbl_card_three] at h
  norm_num at h
  rw [h]

/-! ## The defect is Ramanujan's `τ` -/

/-- `D(1) = −(3/2) τ(1)`, `τ` the `q`-coefficients of Mathlib's `Δ` (`RH.LeechLock.tau`). -/
theorem e8_defect_one_tau : (defect8 2 (e8Shell 1) (Pi.single 0 1) : ℂ) = -(3 / 2) * RH.LeechLock.tau 1 := by
  rw [e8_defect_one, RH.LeechLock.tau_one]
  push_cast
  norm_num

/-- `D(2) = −(3/2) τ(2) = 36`. -/
theorem e8_defect_two_tau : (defect8 4 (e8Shell 2) (Pi.single 0 1) : ℂ) = -(3 / 2) * RH.LeechLock.tau 2 := by
  rw [e8_defect_two, RH.LeechLock.tau_two]
  push_cast
  norm_num

/-- `D(3) = −(3/2) τ(3) = −378`. -/
theorem e8_defect_three_tau : (defect8 6 (e8Shell 3) (Pi.single 0 1) : ℂ) = -(3 / 2) * RH.LeechLock.tau 3 := by
  rw [e8_defect_three, RH.LeechLock.tau_three]
  push_cast
  norm_num

/-- **E8's first break of round symmetry is Ramanujan's `τ`**, on the first three shells: the degree-8 defect of the
norm-`2n` vectors along `e₁` is `−(3/2) τ(n)`. -/
theorem e8_defect_eq_tau (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    (defect8 (2 * n) (e8Shell n) (Pi.single 0 1) : ℂ) = -(3 / 2) * RH.LeechLock.tau n := by
  interval_cases n
  · convert e8_defect_one_tau using 3
    norm_num
  · convert e8_defect_two_tau using 3
    norm_num
  · convert e8_defect_three_tau using 3
    norm_num

/-- The shells `S_1, S_2, S_3` are not spherical 8-designs: the defect `−(3/2) τ(n)` is not zero. -/
theorem e8Shell_not_isDesign_eight (n : ℕ) (h1 : 1 ≤ n) (h3 : n ≤ 3) : ¬ IsDesign 8 (2 * n) (e8Shell n) := by
  intro h
  have h0 := defect8_eq_zero_of_isDesign le_rfl h (Pi.single 0 1)
  interval_cases n
  · norm_num [e8_defect_one] at h0
  · norm_num [e8_defect_two] at h0
  · norm_num [e8_defect_three] at h0

/-! ## One rung down: rank 16 breaks at degree 4

`E8 ⊕ E8` and `D16⁺` have the same theta series (Milnor's pair: 480 roots each). On the roots, the degree-4 moment along
`e₁` tells them apart, and neither is round: the defects are `16` and `40`, both multiples of `τ(1) = 1`. -/

/-- `y = 2v` with `v ∈ E8 ⊕ E8`: each half of `y` satisfies `InE8Dbl`. -/
def InE8E8Dbl (y : Fin 16 → ℤ) : Prop :=
  InE8Dbl (fun i => y (Fin.castAdd 8 i)) ∧ InE8Dbl (fun i => y (Fin.natAdd 8 i))

/-- `y = 2v` with `v ∈ D16⁺ = D16 ∪ (D16 + (½)¹⁶)`: coordinates all even or all odd, `∑ yᵢ ≡ 0 (mod 4)`. -/
def InD16PlusDbl (y : Fin 16 → ℤ) : Prop := (∀ i, y i % 2 = y 0 % 2) ∧ (∑ i, y i) % 4 = 0

/-- The roots of `D16⁺`, doubled: `y` with `InD16PlusDbl y` and `∑ yᵢ² = 8`. -/
def d16PlusRootsDbl : Finset (Fin 16 → ℤ) := dblShell 15 3 8

theorem mem_d16PlusRootsDbl (y : Fin 16 → ℤ) : y ∈ d16PlusRootsDbl ↔ InD16PlusDbl y ∧ ∑ i, y i ^ 2 = 8 :=
  mem_dblShell 15 3 8 (by norm_num) y

theorem sum_sixteen (f : Fin 16 → ℤ) :
    ∑ i, f i = ∑ i : Fin 8, f (Fin.castAdd 8 i) + ∑ i : Fin 8, f (Fin.natAdd 8 i) :=
  Fin.sum_univ_add (a := 8) (b := 8) f

/-- No `E8` vector has doubled norm `1, …, 7`. -/
theorem e8_dbl_small : ∀ m : Fin 7, dblShell 7 3 (((m : ℕ) : ℤ) + 1) = ∅ := by decide +kernel

/-- An `E8` vector of doubled norm below `8` is zero. -/
theorem e8_eq_zero_of_lt (a : Fin 8 → ℤ) (ha : InE8Dbl a) (h8 : ∑ i, a i ^ 2 < 8) : a = 0 := by
  have h0 : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  by_cases hz : ∑ i, a i ^ 2 = 0
  · funext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 hz i (mem_univ i)
    simpa using this
  · exfalso
    have hm : ∑ i, a i ^ 2 = (((⟨(∑ i, a i ^ 2 - 1).toNat, by omega⟩ : Fin 7) : ℕ) : ℤ) + 1 := by
      show _ = (((∑ i, a i ^ 2 - 1).toNat : ℕ) : ℤ) + 1
      omega
    have hmem := (mem_dblShell 7 3 _ (by rw [← hm]; push_cast; linarith) a).2 ⟨ha, hm⟩
    rw [e8_dbl_small] at hmem
    simp at hmem

/-- A vector of `ℤ⁸` put in the first half of `ℤ¹⁶`, zeros in the second. -/
def appendLeft : (Fin 8 → ℤ) ↪ (Fin 16 → ℤ) :=
  ⟨fun a => Fin.append a (0 : Fin 8 → ℤ), fun a b h => by
    funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd 8 i)⟩

/-- A vector of `ℤ⁸` put in the second half of `ℤ¹⁶`, zeros in the first. -/
def appendRight : (Fin 8 → ℤ) ↪ (Fin 16 → ℤ) :=
  ⟨fun b => Fin.append (0 : Fin 8 → ℤ) b, fun a b h => by
    funext i
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd 8 i)⟩

theorem appendLeft_apply (a : Fin 8 → ℤ) : appendLeft a = Fin.append a (0 : Fin 8 → ℤ) := rfl

theorem appendRight_apply (b : Fin 8 → ℤ) : appendRight b = Fin.append (0 : Fin 8 → ℤ) b := rfl

/-- The roots of `E8 ⊕ E8`, doubled: a root of one summand and zero in the other. -/
def e8e8RootsDbl : Finset (Fin 16 → ℤ) :=
  ((e8ShellDbl 1).map appendLeft).disjUnion ((e8ShellDbl 1).map appendRight) (by
    refine disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨a, ha, rfl⟩ := mem_map.1 h1
    obtain ⟨b, -, hab⟩ := mem_map.1 h2
    have h0 : a = 0 := funext fun i => by
      have := congrFun hab (Fin.castAdd 8 i)
      rw [appendLeft_apply, appendRight_apply, Fin.append_left, Fin.append_left] at this
      simpa using this.symm
    rw [mem_e8ShellDbl, h0] at ha
    simp at ha)

/-- Two `E8` halves of total doubled norm `8`: one of them is a root and the other zero. -/
theorem append_mem_e8e8 (a b : Fin 8 → ℤ) (ha : InE8Dbl a) (hb : InE8Dbl b)
    (hs : ∑ i, a i ^ 2 + ∑ i, b i ^ 2 = 8) :
    (∃ a' ∈ e8ShellDbl 1, appendLeft a' = Fin.append a b) ∨
      (∃ b' ∈ e8ShellDbl 1, appendRight b' = Fin.append a b) := by
  have hA : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  by_cases hlt : ∑ i, a i ^ 2 < 8
  · have a0 := e8_eq_zero_of_lt a ha hlt
    subst a0
    right
    refine ⟨b, (mem_e8ShellDbl 1 b).2 ⟨hb, ?_⟩, rfl⟩
    simpa using hs
  · have b0 := e8_eq_zero_of_lt b hb (by linarith)
    subst b0
    left
    refine ⟨a, (mem_e8ShellDbl 1 a).2 ⟨ha, ?_⟩, rfl⟩
    simpa using hs

theorem mem_e8e8RootsDbl (y : Fin 16 → ℤ) : y ∈ e8e8RootsDbl ↔ InE8E8Dbl y ∧ ∑ i, y i ^ 2 = 8 := by
  have hz : InE8Dbl (0 : Fin 8 → ℤ) := by decide +kernel
  rw [e8e8RootsDbl, mem_disjUnion, mem_map, mem_map, sum_sixteen]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [mem_e8ShellDbl] at ha
      simp only [InE8E8Dbl, appendLeft_apply, Fin.append_left, Fin.append_right]
      refine ⟨⟨ha.1, hz⟩, ?_⟩
      simpa using ha.2
    · rw [mem_e8ShellDbl] at hb
      simp only [InE8E8Dbl, appendRight_apply, Fin.append_left, Fin.append_right]
      refine ⟨⟨hz, hb.1⟩, ?_⟩
      simpa using hb.2
  · rintro ⟨⟨ha, hb⟩, hs⟩
    have h := append_mem_e8e8 _ _ ha hb hs
    rwa [Fin.append_castAdd_natAdd] at h

theorem d16PlusRootsDbl_card : d16PlusRootsDbl.card = 480 := by
  rw [d16PlusRootsDbl, dblShell, card_disjUnion, card_parShell, card_parShell]
  decide +kernel

theorem e8e8RootsDbl_card : e8e8RootsDbl.card = 480 := by
  rw [e8e8RootsDbl, card_disjUnion, card_map, card_map, e8ShellDbl_card_one]

theorem d16PlusRootsDbl_moment : ∑ y ∈ d16PlusRootsDbl, y 0 ^ 4 = 960 := by
  rw [d16PlusRootsDbl, dblShell, sum_disjUnion, sum_pow_parShell_succ, sum_pow_parShell_succ]
  decide +kernel

theorem e8ShellDbl_moment_four_one : ∑ y ∈ e8ShellDbl 1, y 0 ^ 4 = 576 := by
  rw [e8ShellDbl, dblShell, sum_disjUnion, sum_pow_parShell_succ, sum_pow_parShell_succ]
  decide +kernel

theorem appendLeft_zero (a : Fin 8 → ℤ) : appendLeft a 0 = a 0 := by
  rw [appendLeft_apply]
  exact Fin.append_left a 0 (0 : Fin 8)

theorem appendRight_zero (b : Fin 8 → ℤ) : appendRight b 0 = 0 := by
  rw [appendRight_apply]
  exact Fin.append_left 0 b (0 : Fin 8)

theorem e8e8RootsDbl_moment : ∑ y ∈ e8e8RootsDbl, y 0 ^ 4 = 576 := by
  rw [e8e8RootsDbl, sum_disjUnion, sum_map, sum_map]
  simp only [appendLeft_zero, appendRight_zero, e8ShellDbl_moment_four_one]
  simp

/-- Halving the doubled coordinates, in rank 16. -/
def halve16 (y : Fin 16 → ℤ) : Fin 16 → ℚ := fun i => (y i : ℚ) / 2

theorem halve16_injective : Function.Injective halve16 := fun x y h => funext fun i => by
  have := congrFun h i
  simp only [halve16] at this
  exact_mod_cast (div_left_inj' (two_ne_zero)).1 this

/-- The 480 roots of `E8 ⊕ E8`, squared norm 2. -/
def e8e8Roots : Finset (Fin 16 → ℚ) := e8e8RootsDbl.image halve16

/-- The 480 roots of `D16⁺`, squared norm 2. -/
def d16PlusRoots : Finset (Fin 16 → ℚ) := d16PlusRootsDbl.image halve16

/-- The degree-4 departure of `X` (vectors of squared norm `r2` in `ℚ¹⁶`) from the round sphere along `u`, the `k = 4`
case of `IsDesign`. -/
def defect4 (r2 : ℚ) (X : Finset (Fin 16 → ℚ)) (u : Fin 16 → ℚ) : ℚ :=
  ∑ x ∈ X, (x ⬝ᵥ u) ^ 4 - sphereMoment 16 4 * X.card * r2 ^ (4 / 2) * (u ⬝ᵥ u) ^ (4 / 2)

/-- On the round sphere of `ℝ¹⁶`, `E[x₁⁴] = 3/(16·18) = 1/96`. -/
theorem sphereMoment_sixteen_four : sphereMoment 16 4 = 1 / 96 := by
  norm_num [sphereMoment, prod_range_succ]

theorem defect4_eq_zero_of_isDesign {t : ℕ} (ht : 4 ≤ t) {r2 : ℚ} {X : Finset (Fin 16 → ℚ)} (h : IsDesign t r2 X)
    (u : Fin 16 → ℚ) : defect4 r2 X u = 0 := by
  rw [defect4, h 4 ht u, sub_self]

/-- The degree-4 defect along `e₁` of the halves of a set of doubled vectors of norm 8. -/
theorem defect4_roots (S : Finset (Fin 16 → ℤ)) :
    defect4 2 (S.image halve16) (Pi.single 0 1) = ((∑ y ∈ S, y 0 ^ 4 : ℤ) : ℚ) / 16 - S.card / 24 := by
  rw [defect4, sum_image fun a _ b _ h => halve16_injective h, card_image_of_injective _ halve16_injective,
    sphereMoment_sixteen_four, Int.cast_sum, sum_div]
  simp only [dotProduct_single, mul_one, halve16, div_pow, Int.cast_pow, Pi.single_eq_same]
  norm_num
  ring

/-- `E8 ⊕ E8` roots: `∑ x₁⁴ = 36` against the round `480 · 4/96 = 20`; defect `16`. -/
theorem e8e8_defect : defect4 2 e8e8Roots (Pi.single 0 1) = 16 := by
  rw [e8e8Roots, defect4_roots, e8e8RootsDbl_moment, e8e8RootsDbl_card]
  norm_num

/-- `D16⁺` roots: `∑ x₁⁴ = 60` against the round `20`; defect `40`. -/
theorem d16Plus_defect : defect4 2 d16PlusRoots (Pi.single 0 1) = 40 := by
  rw [d16PlusRoots, defect4_roots, d16PlusRootsDbl_moment, d16PlusRootsDbl_card]
  norm_num

/-- The `E8 ⊕ E8` defect is `16 τ(1)`. -/
theorem e8e8_defect_tau : (defect4 2 e8e8Roots (Pi.single 0 1) : ℂ) = 16 * RH.LeechLock.tau 1 := by
  rw [e8e8_defect, RH.LeechLock.tau_one]
  norm_num

/-- The `D16⁺` defect is `40 τ(1)`. -/
theorem d16Plus_defect_tau : (defect4 2 d16PlusRoots (Pi.single 0 1) : ℂ) = 40 * RH.LeechLock.tau 1 := by
  rw [d16Plus_defect, RH.LeechLock.tau_one]
  norm_num

/-- Milnor's pair in degree 4: the same number of roots, different degree-4 defects; neither root set is a spherical
4-design. -/
theorem milnor_pair_degree_four :
    e8e8Roots.card = d16PlusRoots.card ∧
      defect4 2 e8e8Roots (Pi.single 0 1) ≠ defect4 2 d16PlusRoots (Pi.single 0 1) ∧
      ¬ IsDesign 4 2 e8e8Roots ∧ ¬ IsDesign 4 2 d16PlusRoots := by
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [e8e8Roots, d16PlusRoots, card_image_of_injective _ halve16_injective,
      card_image_of_injective _ halve16_injective, e8e8RootsDbl_card, d16PlusRootsDbl_card]
  · rw [e8e8_defect, d16Plus_defect]
    norm_num
  · have := defect4_eq_zero_of_isDesign le_rfl h (Pi.single 0 1)
    rw [e8e8_defect] at this
    norm_num at this
  · have := defect4_eq_zero_of_isDesign le_rfl h (Pi.single 0 1)
    rw [d16Plus_defect] at this
    norm_num at this

end RH.E8Anisotropy
