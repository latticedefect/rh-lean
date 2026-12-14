import Vendor.Whole.Dec14.GapSurvival.GapSurvival
import Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge
import Definitions.Def_RH_Thesis_Cert83

/-!
# Closed walks at a vertex of a Brandt graph: the ballot expansion, the universal start, photon and matter

Tom, 2026-12-14: "put it all in the tree"; for this module, "Yes, build them".

Source: `new-physics/fresh_start` notes 67–70 (the "Wilson–Dirac magnetic correlator" `M_k = −(B₂(p)ᵏ)₀₀` at vertex 0,
its table `1, 1, 3, 5, 15, 29, 91, 189, …` at 167, the readings `15 = H(167)`, `H(263) = 13`, and the "photon channel"
`3ᵏ/H(p)`), as corrected by the 2026-12-14 reader (`intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md`, item 3).
Everything here is written fresh from the built tree.

* **§1 The ballot expansion** (`pow_eq_sum`, `pow_eq_sum_heckeMat`, `ballot_expansion`). For any square matrix `T` over
  a commutative ring and any scalar `q`, with `T_{p^j}` the matrix Hecke polynomials of `RH.GapSurvival.heckeMat`
  (`T_{p^0} = 1`, `T_{p^1} = T`, `T·T_{p^j} = T_{p^{j+1}} + q·T_{p^{j−1}}`):
  `Tᵏ = Σ_{j ≤ k, k − j even} m(k, j)·q^{(k−j)/2}·T_{p^j}`, `m(k, j) = C(k, (k−j)/2) − C(k, (k−j)/2 − 1)` (`ballot`).
  It is formal: induction on `k` from the recursion alone (`walkCoeff_succ_zero`, `walkCoeff_succ_succ`). The
  `m(k, j)` are the spin-½ Clebsch–Gordan multiplicities: they obey `½ ⊗ j/2 = (j + 1)/2 ⊕ (j − 1)/2`
  (`mult_succ_succ`, `mult_succ_zero`), are counts (`mult_nonneg`), and `χ₁(θ)ᵏ = Σ_j m(k, j) χ_j(θ)`
  (`su2Char_one_pow`, the case `q = 1` through `RH.BoostRotation.heckePow_rotation`). Rows `k ≤ 8`: `mult_table`.
* **§2 The universal start at a vertex** (`diag_pow_eq`, `vertex_universal`, `vertex_departure`). `(Tᵏ)_vv =
  Σ_j c(k, j)(T_{p^j})_vv`; while `(T_{p^j})_vv = 1` for `1 ≤ j ≤ k` it is `Σ_j m(k, j) q^{(k−j)/2}` (`universalWalk`),
  whatever the graph. At `q = 2`: `1, 1, 3, 5, 15, 29, 87, 181, 543` (`universalWalk_two`). On `B₂(167)`, vertex 0
  (the class of `j = 1728`, as the reader and Sage index it): `(T_{2^j})₀₀ = 1, 1, 1, 1, 1, 1, 5, 9, 13, 33` for
  `j ≤ 9` (`hecke_diag_167`), so the walks are universal for `k ≤ 5` and depart at `k = 6`: `T₆₄(0,0) = 5`,
  `(B⁶)₀₀ = 91 = 87 + m(6, 6)·4` (`departure_167`, `walks_167`).
* **§3 Photon and matter at 167** (`walk_split`, `photon_weight`, `matter_bound`, `matter_over_photon`,
  `photon_matter_167`). Through the mass-symmetrisation `S = M^{1/2} B M^{−1/2}` (`RH.GapSurvival.S167_herm`,
  `B167_diag`): `(Bᵏ)₀₀ = Σ_i U₀ᵢ² λ_iᵏ` with weights summing to 1. The photon (`λ = 3`) weighs `π₀ = 3/83`, the
  Eichler weight of vertex 0, `(1/w₀)/Σ(1/w_i) = (1/2)/(83/6)` (`photon_weight_eichler`); the matter weighs
  `1 − π₀ = 80/83` (`matter_weight`) and, by Ramanujan (`RH.GapSurvival.ramanujan_two`), has `|λ| ≤ 2√2`. So
  `(Bᵏ)₀₀ = 3ᵏ·3/83 + matter`, `|matter| ≤ (80/83)(2√2)ᵏ`, and matter over photon is at most
  `((1 − π₀)/π₀)·sechᵏ η₂ = (80/3)(2√2/3)ᵏ`, the time dilation of `RH.BoostRotation` per step.

**What it corrects.** "`(B⁴)₀₀ = 15 = H(167)`" is wrong: `15 = Σ_j m(4, j) 2^{(4−j)/2}` at every vertex with
`(T_{2^j})₀₀ = 1` for `j ≤ 4`, whatever the class number. The tree has `B₂(83)` (`RH.Thesis.Cert83.brandt`, 8 classes),
and there too `(B⁴)₀₀ = 15` (`fifteen_at_83`, `fifteen_not_class_number`); Sage gives the same 15 at 197, 263, 349
(class numbers 17, 23, 29; receipt `compute/receipts/2026-12-14_vertex_walks/`). The class number of 263 is 23, not
13 (receipt; not in Lean). The "photon channel" `3ᵏ/H(p)` is wrong: the photon part is `3ᵏ·π₀` with `π₀` the Eichler
weight of the vertex, `3/83` at 167, not `1/15`.

New data: none. `B167` is the tree's `RH.Thesis.Framework.Brandt.B167`; `B₂(83)` is the tree's
`RH.Thesis.Cert83.brandt`.
-/

set_option autoImplicit false

namespace RH.VertexWalks

open Real Matrix RH.BoostRotation RH.GapSurvival
open RH.Thesis.Framework.Brandt (B167)

/-! ## 1. The ballot expansion -/

/-- The ballot number `C(k, i) − C(k, i − 1)`, with `C(k, −1) = 0`. -/
def ballot (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => (k.choose (i + 1) : ℤ) - k.choose i

theorem ballot_zero (k : ℕ) : ballot k 0 = 1 := rfl

theorem ballot_succ (k i : ℕ) : ballot k (i + 1) = (k.choose (i + 1) : ℤ) - k.choose i := rfl

/-- **Pascal for the ballot numbers**: `b(k + 1, i + 1) = b(k, i + 1) + b(k, i)`. -/
theorem ballot_succ_succ (k i : ℕ) : ballot (k + 1) (i + 1) = ballot k (i + 1) + ballot k i := by
  cases i with
  | zero => simp only [ballot, Nat.choose_succ_succ', Nat.choose_zero_right]; push_cast; ring
  | succ i => simp only [ballot, Nat.choose_succ_succ']; push_cast; ring

/-- The middle of an even row is the middle of the odd row before it: `b(2i + 2, i + 1) = b(2i + 1, i)`. -/
theorem ballot_central (i : ℕ) : ballot (2 * i + 2) (i + 1) = ballot (2 * i + 1) i := by
  rw [ballot_succ_succ, ballot_succ, Nat.choose_symm_half]; ring

/-- The coefficient of `T_{p^j}` in `Tᵏ`: `b(k, (k − j)/2) q^{(k − j)/2}` when `j ≤ k` and `k − j` is even, else `0`. -/
def walkCoeff {R : Type*} [CommRing R] (q : R) (k j : ℕ) : R :=
  if j ≤ k ∧ Even (k - j) then (ballot k ((k - j) / 2) : R) * q ^ ((k - j) / 2) else 0

section Coeff

variable {R : Type*} [CommRing R] (q : R)

theorem walkCoeff_even (j i : ℕ) : walkCoeff q (j + 2 * i) j = (ballot (j + 2 * i) i : R) * q ^ i := by
  have h1 : j + 2 * i - j = 2 * i := by omega
  have h2 : 2 * i / 2 = i := by omega
  simp [walkCoeff, h1, h2]

theorem walkCoeff_odd (j i : ℕ) : walkCoeff q (j + 2 * i + 1) j = 0 := by
  have h1 : j + 2 * i + 1 - j = 2 * i + 1 := by omega
  simp [walkCoeff, h1]

theorem walkCoeff_of_lt {k j : ℕ} (h : k < j) : walkCoeff q k j = 0 := by
  simp [walkCoeff, not_le.2 h]

theorem cases_kj (k j : ℕ) : k < j ∨ (∃ i, k = j + 2 * i) ∨ ∃ i, k = j + 2 * i + 1 := by
  rcases lt_or_ge k j with h | h
  · exact Or.inl h
  · obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' (k - j)
    · exact Or.inr (Or.inl ⟨i, by omega⟩)
    · exact Or.inr (Or.inr ⟨i, by omega⟩)

theorem walkCoeff_self (j : ℕ) : walkCoeff q j j = 1 := by
  simp [walkCoeff, ballot]

theorem walkCoeff_succ_self (j : ℕ) : walkCoeff q (j + 1) j = 0 := by
  have h := walkCoeff_odd q j 0
  simpa only [Nat.mul_zero, Nat.add_zero] using h

theorem walkCoeff_zero_left (j : ℕ) : walkCoeff q 0 j = if j = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp [walkCoeff, ballot]
  · rw [walkCoeff_of_lt q h, if_neg (by omega)]

/-- **One more step at the bottom**: `c(k + 1, 0) = q c(k, 1)`. -/
theorem walkCoeff_succ_zero (k : ℕ) : walkCoeff q (k + 1) 0 = q * walkCoeff q k 1 := by
  rcases cases_kj k 1 with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · -- k = 0
    have hk : k = 0 := by omega
    subst hk
    rw [walkCoeff_of_lt q (by omega : 0 < 1), walkCoeff_succ_self, mul_zero]
  · -- k + 1 = 2i + 2
    have e1 := walkCoeff_even q 0 (i + 1)
    have e2 := walkCoeff_even q 1 i
    rw [show 0 + 2 * (i + 1) = 1 + 2 * i + 1 by ring] at e1
    rw [e1, e2, show 1 + 2 * i + 1 = 2 * i + 2 by ring, ballot_central, show 1 + 2 * i = 2 * i + 1 by ring,
      pow_succ]
    ring
  · -- k + 1 = 2i + 3, odd
    have e1 := walkCoeff_odd q 0 (i + 1)
    have e2 := walkCoeff_odd q 1 i
    rw [show 0 + 2 * (i + 1) + 1 = 1 + 2 * i + 1 + 1 by ring] at e1
    rw [e1, e2, mul_zero]

/-- **One more step in the middle**: `c(k + 1, j + 1) = c(k, j) + q c(k, j + 2)` (the tensor rule
`½ ⊗ j/2 = (j + 1)/2 ⊕ (j − 1)/2`, read off the Hecke recursion). -/
theorem walkCoeff_succ_succ (k j : ℕ) :
    walkCoeff q (k + 1) (j + 1) = walkCoeff q k j + q * walkCoeff q k (j + 2) := by
  rcases cases_kj k j with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [walkCoeff_of_lt q (by omega), walkCoeff_of_lt q h, walkCoeff_of_lt q (by omega)]; ring
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [walkCoeff_of_lt q (by omega : j < j + 2), walkCoeff_self, walkCoeff_self]
      ring
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e1 := walkCoeff_even q (j + 1) (i + 1)
      have e2 := walkCoeff_even q j (i + 1)
      have e3 := walkCoeff_even q (j + 2) i
      rw [show j + 1 + 2 * (i + 1) = j + 2 * (i + 1) + 1 by ring] at e1
      rw [show j + 2 + 2 * i = j + 2 * (i + 1) by ring] at e3
      rw [e1, e2, e3, show j + 2 * (i + 1) + 1 = (j + 2 * (i + 1)) + 1 from rfl, ballot_succ_succ]
      push_cast
      ring
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [walkCoeff_of_lt q (by omega : j + 1 < j + 2), walkCoeff_succ_self, walkCoeff_succ_self]
      ring
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e1 := walkCoeff_odd q (j + 1) (i + 1)
      have e2 := walkCoeff_odd q j (i + 1)
      have e3 := walkCoeff_odd q (j + 2) i
      rw [show j + 1 + 2 * (i + 1) + 1 = j + 2 * (i + 1) + 1 + 1 by ring] at e1
      rw [show j + 2 + 2 * i + 1 = j + 2 * (i + 1) + 1 by ring] at e3
      rw [e1, e2, e3]
      ring

end Coeff

section Expansion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **The ballot expansion in any algebra.** If `U₀ = 1`, `U₁ = T` and `U_{k+2} = T U_{k+1} − q U_k` (Hecke's
recursion `T_p T_{p^{k+1}} = T_{p^{k+2}} + q T_{p^k}`), then `Tᵏ = Σ_{j ≤ k} c(k, j) U_j`. By induction on `k`, from
the recursion only. -/
theorem pow_eq_sum (q : R) (T : A) (U : ℕ → A) (h0 : U 0 = 1) (h1 : U 1 = T)
    (hrec : ∀ k, U (k + 2) = T * U (k + 1) - q • U k) (k : ℕ) :
    T ^ k = ∑ j ∈ Finset.range (k + 1), walkCoeff q k j • U j := by
  induction k with
  | zero => simp [walkCoeff_self, h0]
  | succ k ih =>
    have hT : ∀ j, T * U (j + 1) = U (j + 1 + 1) + q • U j := fun j => by rw [hrec]; abel
    have hT0 : T * U 0 = U (0 + 1) := by rw [h0, mul_one, zero_add, h1]
    -- the left side
    have hL : T ^ (k + 1) = ∑ j ∈ Finset.range k, walkCoeff q k (j + 1) • U (j + 1 + 1) +
        ∑ j ∈ Finset.range k, (q * walkCoeff q k (j + 1)) • U j + walkCoeff q k 0 • U (0 + 1) := by
      rw [pow_succ', ih, Finset.mul_sum]
      simp_rw [mul_smul_comm]
      rw [Finset.sum_range_succ', hT0]
      simp_rw [hT, smul_add, smul_smul, Finset.sum_add_distrib, mul_comm (walkCoeff q k _) q]
    -- the right side
    have hA1 : ∑ j ∈ Finset.range (k + 1), walkCoeff q k j • U (j + 1) =
        ∑ j ∈ Finset.range k, walkCoeff q k (j + 1) • U (j + 1 + 1) + walkCoeff q k 0 • U (0 + 1) :=
      Finset.sum_range_succ' (fun j => walkCoeff q k j • U (j + 1)) k
    have hA2 : ∑ j ∈ Finset.range (k + 1), (q * walkCoeff q k (j + 1 + 1)) • U (j + 1) +
        (q * walkCoeff q k (0 + 1)) • U 0 = ∑ j ∈ Finset.range k, (q * walkCoeff q k (j + 1)) • U j := by
      rw [← Finset.sum_range_succ' (fun j => (q * walkCoeff q k (j + 1)) • U j) (k + 1),
        Finset.sum_range_succ, Finset.sum_range_succ, walkCoeff_of_lt q (by omega : k < k + 1 + 1),
        walkCoeff_of_lt q (by omega : k < k + 1)]
      simp
    have hR : ∑ j ∈ Finset.range (k + 1 + 1), walkCoeff q (k + 1) j • U j =
        ∑ j ∈ Finset.range (k + 1), walkCoeff q k j • U (j + 1) +
          (∑ j ∈ Finset.range (k + 1), (q * walkCoeff q k (j + 1 + 1)) • U (j + 1) +
            (q * walkCoeff q k (0 + 1)) • U 0) := by
      rw [Finset.sum_range_succ', walkCoeff_succ_zero]
      simp_rw [walkCoeff_succ_succ, add_smul, Finset.sum_add_distrib]
      rw [add_assoc]
    rw [hL, hR, hA1, hA2]
    abel

end Expansion

section Specialise

variable {R : Type*} [CommRing R]

/-- **The ballot expansion for the matrix Hecke polynomials**: `Tᵏ = Σ_{j ≤ k} c(k, j) T_{p^j}`, `T_{p^j} =
heckeMat q T j` (`RH.GapSurvival.heckeMat`), for every square matrix `T` and scalar `q`. -/
theorem pow_eq_sum_heckeMat {ι : Type*} [Fintype ι] [DecidableEq ι] (q : R) (T : Matrix ι ι R) (k : ℕ) :
    T ^ k = ∑ j ∈ Finset.range (k + 1), walkCoeff q k j • heckeMat q T j :=
  pow_eq_sum q T (heckeMat q T) rfl rfl (fun _ => rfl) k

/-- The same for the scalar Hecke sequence (`RH.GapSurvival.heckeSeq`): `λᵏ = Σ_j c(k, j) a_{p^j}(λ)`. -/
theorem pow_eq_sum_heckeSeq (q lam : R) (k : ℕ) :
    lam ^ k = ∑ j ∈ Finset.range (k + 1), walkCoeff q k j * heckeSeq q lam j := by
  have := pow_eq_sum q lam (heckeSeq q lam) rfl rfl (fun _ => by simp [heckeSeq]) k
  simpa only [smul_eq_mul] using this

/-- **The ballot expansion, as stated** (Tom's reader of `fresh_start` 67–70): `Tᵏ = Σ m(k, j) q^{(k − j)/2} T_{p^j}`
over `j ≤ k` with `k − j` even, `m(k, j) = C(k, (k − j)/2) − C(k, (k − j)/2 − 1)`. -/
theorem ballot_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (q : R) (T : Matrix ι ι R) (k : ℕ) :
    T ^ k = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => Even (k - j)),
      ((ballot k ((k - j) / 2) : R) * q ^ ((k - j) / 2)) • heckeMat q T j := by
  rw [pow_eq_sum_heckeMat, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  by_cases he : Even (k - j)
  · rw [if_pos he, walkCoeff, if_pos ⟨hjk, he⟩]
  · rw [if_neg he, walkCoeff, if_neg (fun h => he h.2), zero_smul]

end Specialise

/-! ### The multiplicities are the spin-½ Clebsch–Gordan numbers -/

/-- `m(k, j)`: the multiplicity of spin `j/2` in `(spin ½)^{⊗k}`, i.e. `c(k, j)` at `q = 1`. -/
def mult (k j : ℕ) : ℤ := walkCoeff (1 : ℤ) k j

theorem mult_eq (k j : ℕ) : mult k j = if j ≤ k ∧ Even (k - j) then ballot k ((k - j) / 2) else 0 := by
  simp [mult, walkCoeff]

theorem walkCoeff_eq_mult {R : Type*} [CommRing R] (q : R) (k j : ℕ) :
    walkCoeff q k j = (mult k j : R) * q ^ ((k - j) / 2) := by
  rw [mult_eq, walkCoeff]
  split_ifs <;> simp

/-- **The tensor rule** `½ ⊗ j/2 = (j + 1)/2 ⊕ (j − 1)/2`: `m(k + 1, j + 1) = m(k, j) + m(k, j + 2)`. -/
theorem mult_succ_succ (k j : ℕ) : mult (k + 1) (j + 1) = mult k j + mult k (j + 2) := by
  simp only [mult, walkCoeff_succ_succ, one_mul]

/-- `½ ⊗ 0 = ½` at the bottom: `m(k + 1, 0) = m(k, 1)`. -/
theorem mult_succ_zero (k : ℕ) : mult (k + 1) 0 = mult k 1 := by
  simp only [mult, walkCoeff_succ_zero, one_mul]

theorem mult_zero_left (j : ℕ) : mult 0 j = if j = 0 then 1 else 0 := walkCoeff_zero_left 1 j

/-- The rows `k = 0, …, 8` of `m(k, j)`, `j = 0, …, k` (the reader's `cg(k)`). -/
theorem mult_table :
    (List.range 9).map (fun k => (List.range (k + 1)).map (mult k)) =
      [[1], [0, 1], [1, 0, 1], [0, 2, 0, 1], [2, 0, 3, 0, 1], [0, 5, 0, 4, 0, 1], [5, 0, 9, 0, 5, 0, 1],
        [0, 14, 0, 14, 0, 6, 0, 1], [14, 0, 28, 0, 20, 0, 7, 0, 1]] := by
  decide +kernel

/-- The ballot numbers in range are counts: `0 ≤ b(k, i)` for `2i ≤ k`. -/
theorem ballot_nonneg {k i : ℕ} (h : 2 * i ≤ k) : 0 ≤ ballot k i := by
  rcases i with _ | i
  · simp [ballot]
  · rw [ballot_succ, sub_nonneg]
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by omega)

theorem mult_nonneg (k j : ℕ) : 0 ≤ mult k j := by
  rw [mult_eq]
  split_ifs with h
  · obtain ⟨hjk, r, hr⟩ := h
    exact ballot_nonneg (by omega)
  · exact le_rfl

/-- **The spin-½ character to the `k`-th power**: `χ₁(θ)ᵏ = Σ_j m(k, j) χ_j(θ)`, the decomposition of
`(spin ½)^{⊗k}` (`RH.BoostRotation.su2Char`; `RH.ClassGaugeBridge.clebschGordan` is its step). -/
theorem su2Char_one_pow (θ : ℝ) (k : ℕ) :
    su2Char 1 θ ^ k = ∑ j ∈ Finset.range (k + 1), (mult k j : ℝ) * su2Char j θ := by
  rw [pow_eq_sum_heckeSeq (1 : ℝ) (su2Char 1 θ) k]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : heckeSeq (1 : ℝ) (su2Char 1 θ) j = su2Char j θ := by
    have h := heckePow_rotation (q := 1) zero_le_one θ j
    rw [sqrt_one, one_pow, one_mul, mul_one, ← su2Char_one] at h
    rw [← heckePow_eq_heckeSeq, h]
  rw [hc, walkCoeff_eq_mult, one_pow, mul_one]

/-! ## 2. The universal start at a vertex -/

/-- `Σ_j c(k, j)`: the closed `k`-walks at a vertex where every `T_{p^j}` has diagonal entry `1`. -/
def universalWalk {R : Type*} [CommRing R] (q : R) (k : ℕ) : R := ∑ j ∈ Finset.range (k + 1), walkCoeff q k j

section Vertex

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed walks at a vertex**: `(Tᵏ)_vv = Σ_j c(k, j) (T_{p^j})_vv`. -/
theorem diag_pow_eq (q : R) (T : Matrix ι ι R) (k : ℕ) (v : ι) :
    (T ^ k) v v = ∑ j ∈ Finset.range (k + 1), walkCoeff q k j * heckeMat q T j v v := by
  rw [pow_eq_sum_heckeMat q T k, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- **The universal start**: while `(T_{p^j})_vv = 1` for `1 ≤ j ≤ k`, `(Tᵏ)_vv = Σ_j m(k, j) q^{(k − j)/2}`, whatever
the graph. -/
theorem vertex_universal (q : R) (T : Matrix ι ι R) {k : ℕ} {v : ι}
    (h : ∀ j, 1 ≤ j → j ≤ k → heckeMat q T j v v = 1) : (T ^ k) v v = universalWalk q k := by
  rw [diag_pow_eq q T k v, universalWalk]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp [heckeMat]
  · rw [h j hpos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), mul_one]

/-- **The departure**: `(Tᵏ)_vv = Σ_j c(k, j) + Σ_j c(k, j) ((T_{p^j})_vv − 1)`. -/
theorem vertex_departure (q : R) (T : Matrix ι ι R) (k : ℕ) (v : ι) :
    (T ^ k) v v = universalWalk q k + ∑ j ∈ Finset.range (k + 1), walkCoeff q k j * (heckeMat q T j v v - 1) := by
  rw [diag_pow_eq q T k v, universalWalk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Vertex

/-- **At `q = 2`**: `Σ_j m(k, j) 2^{(k − j)/2} = 1, 1, 3, 5, 15, 29, 87, 181, 543` for `k = 0, …, 8`. -/
theorem universalWalk_two :
    (List.range 9).map (universalWalk (2 : ℤ)) = [1, 1, 3, 5, 15, 29, 87, 181, 543] := by
  decide +kernel

/-! ### Level 167 -/

/-- **`(T_{2^j})₀₀` on `B₂(167)` for `j = 0, …, 9`**: `1` up to `j = 5`, then `5, 9, 13, 33`. Vertex `0` is the class
of `j = 1728` (Eichler weight 2), Sage's and the reader's vertex `0`. -/
theorem hecke_diag_167 :
    (List.range 10).map (fun j => heckeMat (2 : ℤ) B167 j 0 0) = [1, 1, 1, 1, 1, 1, 5, 9, 13, 33] := by
  decide +kernel


theorem hecke_diag_167_le_five : ∀ j, j ≤ 5 → heckeMat (2 : ℤ) B167 j 0 0 = 1 := by
  intro j hj
  interval_cases j <;> decide +kernel

/-- **Closed walks at vertex 0 of `B₂(167)`, `k = 0, …, 9`** (the reader's table; checked directly). -/
theorem walks_167 :
    (List.range 10).map (fun k => (B167 ^ k) 0 0) = [1, 1, 3, 5, 15, 29, 91, 189, 611, 1341] := by
  decide +kernel

/-- **167 starts universally and departs at `k = 6`**: `(T_{2^j})₀₀ = 1` for `j ≤ 5`, so `(Bᵏ)₀₀` for `k ≤ 5` is the
universal `1, 1, 3, 5, 15, 29`; at `j = 6` `T₆₄(0,0) = 5`, and `(B⁶)₀₀ = 91 = 87 + m(6, 6)·(5 − 1)`. -/
theorem departure_167 :
    (∀ k, k ≤ 5 → (B167 ^ k) 0 0 = universalWalk (2 : ℤ) k) ∧ heckeMat (2 : ℤ) B167 6 0 0 = 5 ∧
      universalWalk (2 : ℤ) 6 = 87 ∧ (B167 ^ 6) 0 0 = 91 ∧
      (B167 ^ 6) 0 0 = universalWalk (2 : ℤ) 6 + mult 6 6 * (heckeMat (2 : ℤ) B167 6 0 0 - 1) := by
  have h5 := hecke_diag_167_le_five
  refine ⟨fun k hk => vertex_universal 2 B167 fun j _ hj => h5 j (hj.trans hk), by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  rw [vertex_departure 2 B167 6 0, Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj => by rw [h5 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), sub_self, mul_zero],
    zero_add, walkCoeff_eq_mult]
  simp

/-! ### Level 83: the same 15 with eight classes

`RH.Thesis.Cert83.brandt` is `B₂(83)` (Sage's `BrandtModule(83).hecke_matrix(2)`, 8 classes; vertex 0 is `j = 1728`, mass
`3 = 6/2`). Its `(T_{2^j})₀₀` is `1` for `j ≤ 4`, so its `(B⁴)₀₀` is also `15`: the `15` is `Σ_j m(4, j) 2^{(4−j)/2}`,
not the class number of 167. -/

theorem hecke_diag_83 :
    (List.range 6).map (fun j => heckeMat (2 : ℤ) RH.Thesis.Cert83.brandt j 0 0) = [1, 1, 1, 1, 1, 5] := by
  decide +kernel

/-- **`(B⁴)₀₀ = 15` at level 83, with 8 classes**; 83 departs at `k = 5` (`T₃₂(0,0) = 5`, `(B⁵)₀₀ = 33 ≠ 29`). -/
theorem fifteen_at_83 :
    (RH.Thesis.Cert83.brandt ^ 4) 0 0 = universalWalk (2 : ℤ) 4 ∧ (RH.Thesis.Cert83.brandt ^ 4) 0 0 = 15 ∧
      Fintype.card (Fin 8) = 8 ∧ (RH.Thesis.Cert83.brandt ^ 5) 0 0 = 33 ∧ universalWalk (2 : ℤ) 5 = 29 := by
  have h4 : ∀ j, j ≤ 4 → heckeMat (2 : ℤ) RH.Thesis.Cert83.brandt j 0 0 = 1 := by
    intro j hj
    interval_cases j <;> decide +kernel
  exact ⟨vertex_universal 2 _ fun j _ hj => h4 j hj, by decide +kernel, by simp, by decide +kernel,
    by decide +kernel⟩

/-- **`15 = H(167)` is a coincidence of 167**: `(B⁴)₀₀ = 15` at 167 (15 classes) and at 83 (8 classes). -/
theorem fifteen_not_class_number :
    (B167 ^ 4) 0 0 = 15 ∧ (RH.Thesis.Cert83.brandt ^ 4) 0 0 = 15 ∧ Fintype.card (Fin 15) ≠ Fintype.card (Fin 8) :=
  ⟨by decide +kernel, fifteen_at_83.2.1, by simp⟩

/-! ## 3. Photon and matter at 167

In the mass-symmetrised basis `S = M^{1/2} B₂(167) M^{−1/2}` (`RH.GapSurvival.S167_herm`), `B = P diag(λ) Q`
(`B167_diag`) with `P = M^{−1/2} U`, `Q = Uᵀ M^{1/2}`, `U` orthogonal. So `(Bᵏ)₀₀ = Σ_i U₀ᵢ² λ_iᵏ`, weights `U₀ᵢ² ≥ 0`
summing to 1. The photon (`λ = 3`) column is `M^{1/2}1/√83`, so its weight is `m₀/83 = 3/83 = π₀`, the Eichler weight
of vertex 0; the rest weigh `80/83` and, by Ramanujan, have `|λ| ≤ 2√2`. -/

section Spectral

open RH.Thesis.Ramanujan167 (mass167)

theorem BR_pow (k : ℕ) : BR ^ k = P167 * diagonal (fun i => spec167 i ^ k) * Q167 := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [show (diagonal fun _ : Fin 15 => (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one, hPQ]
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rw [B167_diag]
    calc P167 * diagonal (fun i => spec167 i ^ k) * Q167 * (P167 * diagonal spec167 * Q167)
        = P167 * (diagonal (fun i => spec167 i ^ k) * (Q167 * P167) * diagonal spec167) * Q167 := by
          simp only [Matrix.mul_assoc]
      _ = P167 * diagonal (fun i => spec167 i ^ (k + 1)) * Q167 := by
          rw [Q_mul_P, Matrix.mul_one, diagonal_mul_diagonal]
          simp only [pow_succ]

theorem P167_apply (l i : Fin 15) : P167 l i = U167 l i / sqm l := by
  simp only [P167, Matrix.diagonal_mul]; ring

theorem Q167_apply (i l : Fin 15) : Q167 i l = U167 l i * sqm l := by
  simp [Q167, Matrix.mul_diagonal, Matrix.star_apply]

theorem U_mul_star : U167 * star U167 = 1 := Unitary.coe_mul_star_self S167_herm.eigenvectorUnitary

theorem row_orth (l m : Fin 15) : ∑ i, U167 l i * U167 m i = (1 : Matrix (Fin 15) (Fin 15) ℝ) l m := by
  have h := congrFun (congrFun U_mul_star l) m
  simpa [Matrix.mul_apply, Matrix.star_apply] using h

/-- **The walk at vertex 0 is a spectral average**: `(Bᵏ)₀₀ = Σ_i U₀ᵢ² λ_iᵏ`. -/
theorem walk_spectral (k : ℕ) : (BR ^ k) 0 0 = ∑ i, U167 0 i ^ 2 * spec167 i ^ k := by
  rw [BR_pow, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, P167_apply, Q167_apply]
  have := (sqm_pos 0).ne'
  field_simp

/-- The weights sum to 1: `Σ_i U₀ᵢ² = 1`. -/
theorem weight_sum : ∑ i, U167 0 i ^ 2 = 1 := by
  have h := row_orth 0 0
  simpa [sq] using h

/-- The photon columns: an eigenvector of `S` at `λ = 3` is `c · M^{1/2}1` (`RH.GapSurvival.eigen_three_photon`). -/
theorem photon_col {i : Fin 15} (h : spec167 i = 3) : ∃ c : ℝ, ∀ l, U167 l i = c * sqm l := by
  obtain ⟨_, hev⟩ := spec167_eigen i
  rw [h] at hev
  obtain ⟨c, hc⟩ := eigen_three_photon hev
  refine ⟨c, fun l => ?_⟩
  have hl := congrFun hc l
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul, P167_apply] at hl
  have := (sqm_pos l).ne'
  field_simp at hl
  linarith

/-- The matter columns are orthogonal to the photon: `Σ_l U_lᵢ √m_l = 0` (`RH.GapSurvival.perp_of_ne_three`). -/
theorem matter_col {i : Fin 15} (h : spec167 i ≠ 3) : ∑ l, U167 l i * sqm l = 0 := by
  obtain ⟨_, hev⟩ := spec167_eigen i
  have hp := perp_of_ne_three hev h
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, P167_apply] at hp
  rw [← hp]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := (sqm_pos l).ne'
  rw [← sqm_mul_self l]
  field_simp

theorem sqm_sq_sum : ∑ l, sqm l * sqm l = 83 := by
  simp only [sqm_mul_self]
  exact_mod_cast RH.Exchange167.mass_sum

/-- **The photon's weight at vertex 0 is `π₀ = 3/83`**: `Σ_{λᵢ = 3} U₀ᵢ² = m₀/83`. -/
theorem photon_weight : ∑ i ∈ Finset.univ.filter (fun i => spec167 i = 3), U167 0 i ^ 2 = 3 / 83 := by
  set a : Fin 15 → ℝ := fun i => ∑ l, U167 l i * sqm l with ha
  -- `Σ_i U₀ᵢ aᵢ = √m₀` (rows of `U` orthonormal)
  have h1 : ∑ i, U167 0 i * a i = sqm 0 := by
    simp only [ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ i, U167 0 i * (U167 l i * sqm l) = (1 : Matrix (Fin 15) (Fin 15) ℝ) 0 l * sqm l := by
      intro l
      rw [← row_orth 0 l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- only photon columns contribute
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => spec167 i = 3), U167 0 i * a i = sqm 0 := by
    rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => spec167 i = 3)]
    have : ∑ i ∈ Finset.univ.filter (fun i => ¬ spec167 i = 3), U167 0 i * a i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [show a i = 0 from matter_col (Finset.mem_filter.1 hi).2, mul_zero]
    rw [this, add_zero]
  -- on a photon column, `U₀ᵢ² = (U₀ᵢ aᵢ) √m₀ / 83`
  have h3 : ∀ i ∈ Finset.univ.filter (fun i => spec167 i = 3),
      U167 0 i ^ 2 = U167 0 i * a i * (sqm 0 / 83) := by
    intro i hi
    obtain ⟨c, hc⟩ := photon_col (Finset.mem_filter.1 hi).2
    have hai : a i = c * 83 := by
      simp only [ha, hc]
      rw [← sqm_sq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hai, hc 0]
    field_simp
  rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, h2, ← mul_div_assoc, sqm_mul_self]
  norm_num [RH.Thesis.Ramanujan167.mass167]

/-- The matter part of the walk at vertex 0: `Σ_{λᵢ ≠ 3} U₀ᵢ² λᵢᵏ`. -/
noncomputable def matter (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => spec167 i ≠ 3), U167 0 i ^ 2 * spec167 i ^ k

/-- **Photon plus matter**: `(Bᵏ)₀₀ = 3ᵏ·(3/83) + matter k`. -/
theorem walk_split (k : ℕ) : ((B167 ^ k) 0 0 : ℝ) = 3 ^ k * (3 / 83) + matter k := by
  have hcast : ((B167 ^ k) 0 0 : ℝ) = (BR ^ k) 0 0 := by
    rw [show BR = (Int.castRingHom ℝ).mapMatrix B167 from rfl, ← map_pow]
    rfl
  rw [hcast, walk_spectral, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => spec167 i = 3)]
  congr 1
  rw [← photon_weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]
  ring

/-- The matter weights sum to `1 − π₀ = 80/83`. -/
theorem matter_weight : ∑ i ∈ Finset.univ.filter (fun i => spec167 i ≠ 3), U167 0 i ^ 2 = 80 / 83 := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => spec167 i = 3) (fun i => U167 0 i ^ 2)
  rw [weight_sum, photon_weight] at h
  linarith

theorem abs_spec_matter {i : Fin 15} (h : spec167 i ≠ 3) : |spec167 i| ≤ 2 * √2 := by
  obtain ⟨hne, hev⟩ := spec167_eigen i
  exact ramanujan_two ⟨hne, perp_of_ne_three hev h, hev⟩

/-- **The matter bound**: `|matter k| ≤ (80/83)(2√2)ᵏ`. -/
theorem matter_bound (k : ℕ) : |matter k| ≤ 80 / 83 * (2 * √2) ^ k := by
  rw [← matter_weight, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (U167 0 i)), abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_spec_matter (Finset.mem_filter.1 hi).2) k)
    (sq_nonneg _)

/-- `sech η₂ = 2√2/3`. -/
theorem sech_two : 1 / cosh (rapidity 2) = 2 * √2 / 3 := by
  rw [cosh_rapidity_two, one_div_div]

/-- **Matter over photon is at most `(80/3) sechᵏ η₂`**: the time dilation `2√2/3` per step. -/
theorem matter_over_photon (k : ℕ) :
    |matter k| / (3 ^ k * (3 / 83)) ≤ 80 / 3 * (1 / cosh (rapidity 2)) ^ k := by
  rw [sech_two, div_le_iff₀ (by positivity)]
  have e : 80 / 3 * (2 * √2 / 3) ^ k * (3 ^ k * (3 / 83)) = 80 / 83 * (2 * √2) ^ k := by
    rw [div_pow]
    field_simp
  rw [e]
  exact matter_bound k

/-- **The photon weight is the Eichler weight of vertex 0**: `π₀ = (1/w₀)/Σ(1/wᵢ) = (1/2)/(83/6) = 3/83`
(`RH.Exchange167.eichler_mass`, `pi167`), not `1/H(167) = 1/15`. -/
theorem photon_weight_eichler :
    ((1 : ℚ) / RH.Exchange167.w 0) / (∑ i, (1 : ℚ) / RH.Exchange167.w i) = 3 / 83 ∧
      RH.Exchange167.pi167 0 = 3 / 83 ∧ (3 : ℚ) / 83 ≠ 1 / 15 ∧ 1 - (3 : ℚ) / 83 = 80 / 83 ∧
      (1 - (3 : ℚ) / 83) / (3 / 83) = 80 / 3 := by
  have hw : RH.Exchange167.w 0 = 2 := by decide +kernel
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [RH.Exchange167.eichler_mass, hw]; norm_num
  · rw [RH.Exchange167.pi167, hw]; norm_num

/-- **Photon and matter at vertex 0 of `B₂(167)`**, in one statement: the walk is `3ᵏπ₀` plus matter, `π₀ = 3/83`, the
matter is at most `(1 − π₀)(2√2)ᵏ`, and matter over photon at most `((1 − π₀)/π₀) sechᵏ η₂ = (80/3)(2√2/3)ᵏ`. -/
theorem photon_matter_167 (k : ℕ) :
    ((B167 ^ k) 0 0 : ℝ) = 3 ^ k * (3 / 83) + matter k ∧ |matter k| ≤ (1 - 3 / 83) * (2 * √2) ^ k ∧
      |matter k| / (3 ^ k * (3 / 83)) ≤ 80 / 3 * (1 / cosh (rapidity 2)) ^ k ∧
      1 / cosh (rapidity 2) = 2 * √2 / 3 := by
  refine ⟨walk_split k, ?_, matter_over_photon k, sech_two⟩
  have := matter_bound k
  norm_num at this ⊢
  linarith

end Spectral

end RH.VertexWalks
