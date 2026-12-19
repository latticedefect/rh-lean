import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder
import Vendor.Whole.Dec14.ShtukaThree.ShtukaThree
import Vendor.Whole.Dec18.TurokCmHartnollMp.LadderHoles

/-!
# The rank-24 holes beyond the photon

The Niemeier genus (rank 24) has 24 eigen-systems of its gluing. Beyond the photon, six are explicit modes in the tree
(`RH.Rank24Ladder`):
* `Δ₁₁[12]` (`deltaMode τ(p)`);
* `Sym² Δ₁₁ ⊕ [21]` (`sym2Mode τ(p)`);
* `Δ_{w−1}[24 − w] ⊕ [1] ⊕ [2w − 25]` for the cusp forms of weight `w = 16, 18, 20, 22` (`ikedaMode`), with
  `a_w(2) = 216, −528, 456, −288` read from Mathlib's `E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ`.

Their traces at `p = 2` are `−98280, 4192830, 89640, 99792, 533160, 2098332`, eigenvalues of the genus's
2-neighbour matrix (`RH.ShtukaThree.nv_eigen`).

Each mode's trace is a sum of hole traces:
* a cusp form of weight `w` contributes the holes `a·pⁱ` at `q = p^{w−1+2i}`, over-extremal exactly when
  `a² ≤ 4p^{w−1}` (Ramanujan–Deligne for that form) and never extremal (`w − 1` is odd);
* `Sym² Δ` contributes the hole `τ(p)² − 2p¹¹` at `q = p²²`, over-extremal exactly when `0 < τ(p)² < 4p¹¹`, extremal
  exactly when `τ(p) = 0`;
* the rest are sub-extremal pairs `(p^m, p^{22−m})` and one extremal centre `2p¹¹`.

At `p = 2` every cusp hole and the `Sym²` hole are over-extremal. The other 17 eigen-systems are built from the same five
cusp forms, `Sym² Δ₁₁` and four Siegel forms of genus 2 (`RH.Rank24Params`).
-/

namespace RH.Rank24Holes

open Finset Matrix RH.Rank24Ladder

/-! ## 1. Cusp-form holes, any odd weight -/

/-- **`4pᵐ` is never a square for odd `m`.** -/
theorem sq_ne_four_pow_odd {p m : ℕ} (hp : p.Prime) (hm : Odd m) (t : ℤ) : t ^ 2 ≠ 4 * (p : ℤ) ^ m := by
  intro h
  have hfact : Fact p.Prime := ⟨hp⟩
  have h' : t.natAbs ^ 2 = 4 * p ^ m := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have h2 : 2 ∣ t.natAbs := by
    have : 2 ∣ t.natAbs ^ 2 := ⟨2 * p ^ m, by rw [h']; ring⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
  obtain ⟨s, hs⟩ := h2
  have hs2 : s ^ 2 = p ^ m := by
    rw [hs] at h'
    have : 4 * s ^ 2 = 4 * p ^ m := by linarith [h', show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
    omega
  have hv := congrArg (padicValNat p) hs2
  rw [padicValNat.pow s 2, padicValNat.prime_pow] at hv
  obtain ⟨j, rfl⟩ := hm
  omega

/-- **The hole of a cusp eigenvalue** `a·pⁱ` at `q = p^{m+2i}` (`m = w − 1` odd) is over-extremal iff `a² ≤ 4pᵐ`. -/
theorem cusp_hole_iff {p m : ℕ} (hp : p.Prime) (hm : Odd m) (a : ℤ) (i : ℕ) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta ((a : ℝ) * (p : ℝ) ^ i / 4) (√((p : ℝ) ^ (m + 2 * i)) / 2) r ≠ 0) ↔
      a ^ 2 ≤ 4 * (p : ℤ) ^ m := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ (m + 2 * i) := by positivity
  rw [RH.HeckeHoles.hole_no_horizon_iff hq]
  have hne := sq_ne_four_pow_odd hp hm a
  have hpi : (0 : ℝ) < (p : ℝ) ^ (2 * i) := by positivity
  have key : ((a : ℝ) * (p : ℝ) ^ i) ^ 2 < 4 * (p : ℝ) ^ (m + 2 * i) ↔ (a : ℝ) ^ 2 < 4 * (p : ℝ) ^ m := by
    have e1 : ((a : ℝ) * (p : ℝ) ^ i) ^ 2 = (a : ℝ) ^ 2 * (p : ℝ) ^ (2 * i) := by ring
    have e2 : 4 * (p : ℝ) ^ (m + 2 * i) = 4 * (p : ℝ) ^ m * (p : ℝ) ^ (2 * i) := by ring
    rw [e1, e2]
    exact mul_lt_mul_iff_of_pos_right hpi
  rw [key]
  constructor
  · intro h
    have : (a ^ 2 : ℤ) < 4 * (p : ℤ) ^ m := by exact_mod_cast h
    exact this.le
  · intro h
    have : (a ^ 2 : ℤ) < 4 * (p : ℤ) ^ m := lt_of_le_of_ne h hne
    exact_mod_cast this

/-! ## 2. The `Sym² Δ` hole -/

/-- **The `Sym²` hole** `t² − 2P` at `q = P²` is over-extremal iff `0 < t² < 4P`. -/
theorem sym2_hole_iff {P t : ℝ} : (t ^ 2 - 2 * P) ^ 2 < 4 * P ^ 2 ↔ 0 < t ^ 2 ∧ t ^ 2 < 4 * P := by
  have e : (t ^ 2 - 2 * P) ^ 2 - 4 * P ^ 2 = t ^ 2 * (t ^ 2 - 4 * P) := by ring
  constructor
  · intro h
    have hneg : t ^ 2 * (t ^ 2 - 4 * P) < 0 := by linarith
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact absurd h1 (not_lt.2 (sq_nonneg t))
  · rintro ⟨h1, h2⟩
    have : t ^ 2 * (t ^ 2 - 4 * P) < 0 := mul_neg_of_pos_of_neg h1 (by linarith)
    linarith

/-- The `Sym²` hole is extremal iff `t = 0` or `t² = 4P`. -/
theorem sym2_hole_extremal_iff {P t : ℝ} : (t ^ 2 - 2 * P) ^ 2 = 4 * P ^ 2 ↔ t = 0 ∨ t ^ 2 = 4 * P := by
  have e : (t ^ 2 - 2 * P) ^ 2 - 4 * P ^ 2 = t ^ 2 * (t ^ 2 - 4 * P) := by ring
  constructor
  · intro h
    have h0 : t ^ 2 * (t ^ 2 - 4 * P) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · exact Or.inr (by linarith)
  · rintro (rfl | h)
    · ring
    · nlinarith [h]

/-- **The `Sym² Δ` hole is extremal exactly when `τ(p) = 0`** (at a prime: `τ(p)² = 4p¹¹` is impossible). -/
theorem sym2_tau_extremal_iff {p : ℕ} (hp : p.Prime) (t : ℤ) :
    ((t : ℝ) ^ 2 - 2 * (p : ℝ) ^ 11) ^ 2 = 4 * ((p : ℝ) ^ 11) ^ 2 ↔ t = 0 := by
  rw [sym2_hole_extremal_iff]
  have hne := sq_ne_four_pow_odd hp (by decide : Odd 11) t
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · exact absurd (by exact_mod_cast h) hne
  · intro h
    left
    exact_mod_cast h

/-! ## 3. Each mode is a sum of hole traces -/

/-- `Δ₁₁[12]`: twelve cusp holes `t·xⁱ`. -/
theorem deltaMode_holes {R : Type*} [CommSemiring R] (t x : R) : deltaMode t x = ∑ i ∈ range 12, t * x ^ i := by
  rw [deltaMode, bracket, mul_sum]

/-- `Sym² Δ ⊕ [21]`: the `Sym²` hole, the extremal centre `x¹¹ + x¹¹`, and ten sub-extremal pairs `(x^{j+1}, x^{21−j})`. -/
theorem sym2Mode_holes {R : Type*} [CommRing R] (t x : R) :
    sym2Mode t x = (t ^ 2 - 2 * x ^ 11) + (x ^ 11 + x ^ 11) + ∑ j ∈ range 10, (x ^ (j + 1) + x ^ (21 - j)) := by
  simp only [sym2Mode, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- **`Δ₁₅[8] ⊕ [1] ⊕ [7]`** (weight 16): eight cusp holes, the extremal centre, three pairs. -/
theorem ikeda8_holes {R : Type*} [CommSemiring R] (a x : R) :
    ikedaMode 8 a x = ∑ i ∈ range 8, a * x ^ i + (x ^ 11 + x ^ 11) + ∑ j ∈ range 3, (x ^ (8 + j) + x ^ (14 - j)) := by
  simp only [ikedaMode, bracket, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- **`Δ₁₇[6] ⊕ [1] ⊕ [11]`** (weight 18): six cusp holes, the extremal centre, five pairs. -/
theorem ikeda6_holes {R : Type*} [CommSemiring R] (a x : R) :
    ikedaMode 6 a x = ∑ i ∈ range 6, a * x ^ i + (x ^ 11 + x ^ 11) + ∑ j ∈ range 5, (x ^ (6 + j) + x ^ (16 - j)) := by
  simp only [ikedaMode, bracket, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- **`Δ₁₉[4] ⊕ [1] ⊕ [15]`** (weight 20): four cusp holes, the extremal centre, seven pairs. -/
theorem ikeda4_holes {R : Type*} [CommSemiring R] (a x : R) :
    ikedaMode 4 a x = ∑ i ∈ range 4, a * x ^ i + (x ^ 11 + x ^ 11) + ∑ j ∈ range 7, (x ^ (4 + j) + x ^ (18 - j)) := by
  simp only [ikedaMode, bracket, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- **`Δ₂₁[2] ⊕ [1] ⊕ [19]`** (weight 22): two cusp holes, the extremal centre, nine pairs. -/
theorem ikeda2_holes {R : Type*} [CommSemiring R] (a x : R) :
    ikedaMode 2 a x = ∑ i ∈ range 2, a * x ^ i + (x ^ 11 + x ^ 11) + ∑ j ∈ range 9, (x ^ (2 + j) + x ^ (20 - j)) := by
  simp only [ikedaMode, bracket, sum_range_succ, sum_range_zero]
  norm_num
  ring

/-! ## 4. At `p = 2`: the genus's spectrum, every cusp hole over-extremal -/

/-- The six modes at `p = 2` from `τ(2) = −24` and `a_w(2) = 216, −528, 456, −288`. -/
theorem modes_at_two :
    deltaMode (-24 : ℤ) 2 = -98280 ∧ sym2Mode (-24 : ℤ) 2 = 4192830 ∧ ikedaMode 8 (216 : ℤ) 2 = 89640 ∧
      ikedaMode 6 (-528 : ℤ) 2 = 99792 ∧ ikedaMode 4 (456 : ℤ) 2 = 533160 ∧ ikedaMode 2 (-288 : ℤ) 2 = 2098332 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [deltaMode, sym2Mode, ikedaMode, bracket, sum_range_succ]

/-- **They are eigenvalues of the genus's 2-neighbour matrix**: the Nebe–Venkov values at slots 23, 1, 12, 10, 4, 2. -/
theorem modes_in_spectrum :
    RH.ShtukaThree.nvVal 23 = -98280 ∧ RH.ShtukaThree.nvVal 1 = 4192830 ∧ RH.ShtukaThree.nvVal 12 = 89640 ∧
      RH.ShtukaThree.nvVal 10 = 99792 ∧ RH.ShtukaThree.nvVal 4 = 533160 ∧ RH.ShtukaThree.nvVal 2 = 2098332 := by
  decide +kernel

/-- **Ramanujan at `p = 2` for the five forms**: `a² < 4·2^{w−1}` for `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ`, and `τ(2) ≠ 0`. -/
theorem ramanujan_at_two :
    (-24 : ℤ) ^ 2 < 4 * 2 ^ 11 ∧ (216 : ℤ) ^ 2 < 4 * 2 ^ 15 ∧ (-528 : ℤ) ^ 2 < 4 * 2 ^ 17 ∧
      (456 : ℤ) ^ 2 < 4 * 2 ^ 19 ∧ (-288 : ℤ) ^ 2 < 4 * 2 ^ 21 ∧ (-24 : ℤ) ≠ 0 := by
  norm_num

/-- **At `p = 2` every cusp hole of the six modes is over-extremal** (each `i`). -/
theorem cusp_holes_two (i : ℕ) :
    (∀ r : ℝ, RH.HeckeHoles.kerrDelta (((-24 : ℤ) : ℝ) * (2 : ℝ) ^ i / 4) (√((2 : ℝ) ^ (11 + 2 * i)) / 2) r ≠ 0) ∧
      (∀ r : ℝ, RH.HeckeHoles.kerrDelta (((216 : ℤ) : ℝ) * (2 : ℝ) ^ i / 4) (√((2 : ℝ) ^ (15 + 2 * i)) / 2) r ≠ 0) ∧
      (∀ r : ℝ, RH.HeckeHoles.kerrDelta (((-528 : ℤ) : ℝ) * (2 : ℝ) ^ i / 4) (√((2 : ℝ) ^ (17 + 2 * i)) / 2) r ≠ 0) ∧
      (∀ r : ℝ, RH.HeckeHoles.kerrDelta (((456 : ℤ) : ℝ) * (2 : ℝ) ^ i / 4) (√((2 : ℝ) ^ (19 + 2 * i)) / 2) r ≠ 0) ∧
      (∀ r : ℝ, RH.HeckeHoles.kerrDelta (((-288 : ℤ) : ℝ) * (2 : ℝ) ^ i / 4) (√((2 : ℝ) ^ (21 + 2 * i)) / 2) r ≠ 0) := by
  obtain ⟨h12, h16, h18, h20, h22, -⟩ := ramanujan_at_two
  have c := fun (m : ℕ) (hm : Odd m) (a : ℤ) (h : a ^ 2 < 4 * ((2 : ℕ) : ℤ) ^ m) =>
    (cusp_hole_iff (p := 2) Nat.prime_two hm a i).2 h.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using c 11 (by decide) (-24) (by norm_num)
  · simpa using c 15 (by decide) 216 (by norm_num)
  · simpa using c 17 (by decide) (-528) (by norm_num)
  · simpa using c 19 (by decide) 456 (by norm_num)
  · simpa using c 21 (by decide) (-288) (by norm_num)

/-- **The `Sym²` hole at `p = 2` is over-extremal**: `0 < τ(2)² = 576 < 4·2¹¹`. -/
theorem sym2_hole_two : (((-24 : ℝ)) ^ 2 - 2 * (2 : ℝ) ^ 11) ^ 2 < 4 * ((2 : ℝ) ^ 11) ^ 2 := by
  rw [sym2_hole_iff]
  norm_num

/-! ## 5. The seam -/

/-- **The rank-24 holes beyond the photon.** For the six explicit non-photon eigen-systems of the Niemeier genus:
- the decomposition: each trace is a sum of hole traces;
- the cusp holes: over-extremal exactly under Ramanujan for their form, never extremal;
- the `Sym² Δ` hole: over-extremal exactly when `0 < τ(p)² < 4p¹¹`, extremal exactly when `τ(p) = 0`;
- at `p = 2`: the six traces are eigenvalues of the genus's 2-neighbour matrix, and every cusp hole and the `Sym²`
  hole are over-extremal. -/
theorem rank24_holes :
    (∀ t x : ℝ, deltaMode t x = ∑ i ∈ range 12, t * x ^ i) ∧
      (∀ t x : ℝ, sym2Mode t x = (t ^ 2 - 2 * x ^ 11) + (x ^ 11 + x ^ 11) +
        ∑ j ∈ range 10, (x ^ (j + 1) + x ^ (21 - j))) ∧
      (∀ a x : ℝ, ikedaMode 8 a x = ∑ i ∈ range 8, a * x ^ i + (x ^ 11 + x ^ 11) +
        ∑ j ∈ range 3, (x ^ (8 + j) + x ^ (14 - j))) ∧
      (∀ p : ℕ, p.Prime → ∀ m : ℕ, Odd m → ∀ (a : ℤ) (i : ℕ),
        ((∀ r : ℝ, RH.HeckeHoles.kerrDelta ((a : ℝ) * (p : ℝ) ^ i / 4) (√((p : ℝ) ^ (m + 2 * i)) / 2) r ≠ 0) ↔
          a ^ 2 ≤ 4 * (p : ℤ) ^ m)) ∧
      (∀ P t : ℝ, ((t ^ 2 - 2 * P) ^ 2 < 4 * P ^ 2 ↔ 0 < t ^ 2 ∧ t ^ 2 < 4 * P)) ∧
      (∀ p : ℕ, p.Prime → ∀ t : ℤ, ((t : ℝ) ^ 2 - 2 * (p : ℝ) ^ 11) ^ 2 = 4 * ((p : ℝ) ^ 11) ^ 2 ↔ t = 0) ∧
      (∀ k, RH.ShtukaThree.B2 *ᵥ RH.ShtukaThree.nvVec k = RH.ShtukaThree.nvVal k • RH.ShtukaThree.nvVec k) ∧
      (deltaMode (-24 : ℤ) 2 = RH.ShtukaThree.nvVal 23 ∧ sym2Mode (-24 : ℤ) 2 = RH.ShtukaThree.nvVal 1 ∧
        ikedaMode 8 (216 : ℤ) 2 = RH.ShtukaThree.nvVal 12 ∧ ikedaMode 6 (-528 : ℤ) 2 = RH.ShtukaThree.nvVal 10 ∧
        ikedaMode 4 (456 : ℤ) 2 = RH.ShtukaThree.nvVal 4 ∧ ikedaMode 2 (-288 : ℤ) 2 = RH.ShtukaThree.nvVal 2) ∧
      (((-24 : ℝ) ^ 2 - 2 * (2 : ℝ) ^ 11) ^ 2 < 4 * ((2 : ℝ) ^ 11) ^ 2) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := modes_at_two
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := modes_in_spectrum
  exact ⟨deltaMode_holes, sym2Mode_holes, ikeda8_holes, fun _ hp _ hm a i => cusp_hole_iff hp hm a i,
    fun _ _ => sym2_hole_iff, fun _ hp t => sym2_tau_extremal_iff hp t, RH.ShtukaThree.nv_eigen,
    ⟨d1.trans s1.symm, d2.trans s2.symm, d3.trans s3.symm, d4.trans s4.symm, d5.trans s5.symm, d6.trans s6.symm⟩,
    sym2_hole_two⟩

end RH.Rank24Holes
