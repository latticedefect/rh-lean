-- MOVED from intake/raw/plans_2026-11-20/cyclic_code/CyclicCode.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov18.TwoSheets

/-!
# The cyclic code's square-root bound and the coin's flips adding up

* §1 The coin (the quadratic character mod an odd prime `p`, valued in `ℂ`): its Gauss sum has square `χ(−1)·p`
  (Mathlib's `gaussSum_sq`), so the flips weighted by a primitive additive character add up to norm exactly `√p`.
* §2 The binary quadratic-residue code of length `p` as the words `c : ZMod p → ZMod 2` whose transform at `α^k`
  vanishes for every nonzero square `k` (`α` read through a primitive additive character `ψ` of `ZMod p` into a field of
  characteristic 2). The multiplier argument: for a nonsquare `n`, `c * (c ∘ n⁻¹)` is the all-ones word when `c` has
  odd weight, so `p ≤ wt c ^ 2`; when `−1` is a nonsquare, `p ≤ wt c ^ 2 − wt c + 1`.
* §3 The bound at 7 and 23 read off the sealed codes of `RH.TwoSheets` (punctured at `∞`).
* §4 The multiplicity hook: an `m` with `p ≤ m²` and `m ≤ p^{1/2+ε/2}` meets the multiplicity window of
  `RH.StepanovWindows.SizeWindows` at `x = p`.

On the proof path: the multiplicity `m` of the Stepanov count (`RH.AlpoSkeleton.StepanovAt`) has to sit in
`[x^{1/2−ε}, x^{1/2+ε/2}]`; the code's minimum odd weight is a canonical integer at the level that is at least `√p`.
-/

set_option autoImplicit false

namespace RH.CyclicCode

open Finset

/-! ## 1. The coin's flips add up to `√p` -/

/-- The coin mod `p`: the quadratic character of `ZMod p`, valued in `ℂ`. -/
noncomputable def coin (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem coin_ne_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : coin p ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr
    (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))

theorem coin_isQuadratic (p : ℕ) [Fact p.Prime] : (coin p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

/-- The square of the coin's Gauss sum is `χ(−1)·p` (Mathlib's `gaussSum_sq`). -/
theorem gaussSum_coin_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (coin p) ψ ^ 2 = coin p (-1) * p := by
  have h := gaussSum_sq (coin_ne_one hp) (coin_isQuadratic p) hψ
  rwa [ZMod.card] at h

theorem norm_coin_neg_one (p : ℕ) [Fact p.Prime] : ‖coin p (-1)‖ = 1 := by
  have h0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases quadraticChar_dichotomy h0 with h | h <;>
    simp [coin, MulChar.ringHomComp_apply, h]

/-- The coin's flips against a primitive additive character add up to `√p`: `‖Σ χ(a) ψ(a)‖² = p`. -/
theorem norm_sq_gaussSum_coin {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ψ : AddChar (ZMod p) ℂ}
    (hψ : ψ.IsPrimitive) : ‖gaussSum (coin p) ψ‖ ^ 2 = p := by
  rw [← norm_pow, gaussSum_coin_sq hp hψ, norm_mul, norm_coin_neg_one p, one_mul, Complex.norm_natCast]

/-- The same with the standard character `a ↦ e^{2πia/p}`, as a norm: `‖Σ χ(a) e^{2πia/p}‖ = √p`. -/
theorem norm_gaussSum_coin_std {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ‖gaussSum (coin p) ZMod.stdAddChar‖ = Real.sqrt p := by
  rw [← norm_sq_gaussSum_coin hp (ZMod.isPrimitive_stdAddChar p), Real.sqrt_sq (norm_nonneg _)]

/-! ## 2. The quadratic-residue code and the multiplier argument -/

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K 2]

/-- The weight of a binary word on `ZMod p`. -/
def wt (c : ZMod p → ZMod 2) : ℕ := (univ.filter fun x => c x ≠ 0).card

/-- The bits read in `K` (characteristic 2). -/
def cast2 (K : Type*) [Field K] [CharP K 2] : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

/-- The transform of `c` at the frequency `k`: `Σ_x c(x) ψ(k x)` (`ψ(k x) = α^{kx}` for a primitive `p`-th root `α`). -/
def ev (ψ : AddChar (ZMod p) K) (k : ZMod p) (c : ZMod p → ZMod 2) : K :=
  ∑ x, cast2 K (c x) * ψ (k * x)

/-- The binary quadratic-residue code: the transform vanishes at every nonzero square. -/
def QR (ψ : AddChar (ZMod p) K) : Set (ZMod p → ZMod 2) :=
  {c | ∀ k : ZMod p, k ≠ 0 → IsSquare k → ev ψ k c = 0}

/-- The other quadratic-residue code: the transform vanishes at every nonsquare. -/
def NR (ψ : AddChar (ZMod p) K) : Set (ZMod p → ZMod 2) :=
  {c | ∀ k : ZMod p, k ≠ 0 → ¬IsSquare k → ev ψ k c = 0}

/-- The cyclic product (convolution) of two words. -/
def conv (c c' : ZMod p → ZMod 2) (z : ZMod p) : ZMod 2 := ∑ x, c x * c' (z - x)

/-- The multiplier `x ↦ n x` acting on words. -/
def mult (n : ZMod p) (c : ZMod p → ZMod 2) : ZMod p → ZMod 2 := fun x => c (n⁻¹ * x)

/-- The all-ones word. -/
def ones : ZMod p → ZMod 2 := fun _ => 1

theorem ev_add (ψ : AddChar (ZMod p) K) (k : ZMod p) (c c' : ZMod p → ZMod 2) :
    ev ψ k (c + c') = ev ψ k c + ev ψ k c' := by
  simp [ev, add_mul, Finset.sum_add_distrib]

theorem QR_add {ψ : AddChar (ZMod p) K} {c c' : ZMod p → ZMod 2} (hc : c ∈ QR ψ) (hc' : c' ∈ QR ψ) :
    c + c' ∈ QR ψ := fun k hk hs => by rw [ev_add, hc k hk hs, hc' k hk hs, add_zero]

theorem ev_conv (ψ : AddChar (ZMod p) K) (k : ZMod p) (c c' : ZMod p → ZMod 2) :
    ev ψ k (conv c c') = ev ψ k c * ev ψ k c' := by
  unfold ev conv
  rw [Finset.sum_mul_sum]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_).symm
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, map_mul, mul_add, AddChar.map_add_eq_mul]
  ring

theorem ev_mult (ψ : AddChar (ZMod p) K) (k : ZMod p) {n : ZMod p} (hn : n ≠ 0) (c : ZMod p → ZMod 2) :
    ev ψ k (mult n c) = ev ψ (k * n) c := by
  unfold ev mult
  refine (Fintype.sum_bijective (n * ·) (mulLeft_bijective₀ n hn) _ _ fun y => ?_).symm
  simp only [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem isSquare_mul_of_not {a b : ZMod p} (ha : ¬IsSquare a) (hb : ¬IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ IsSquare.zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    (quadraticChar_neg_one_iff_not_isSquare).mpr ha, (quadraticChar_neg_one_iff_not_isSquare).mpr hb]
  norm_num

/-- A nonsquare multiplier carries the code to the other code. -/
theorem mult_mem_NR {ψ : AddChar (ZMod p) K} {n : ZMod p} (hn : ¬IsSquare n) {c : ZMod p → ZMod 2}
    (hc : c ∈ QR ψ) : mult n c ∈ NR ψ := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ IsSquare.zero)
  intro k hk hks
  rw [ev_mult ψ k hn0]
  exact hc _ (mul_ne_zero hk hn0) (isSquare_mul_of_not hks hn)

theorem conv_ev_zero {ψ : AddChar (ZMod p) K} {c c' : ZMod p → ZMod 2} (hc : c ∈ QR ψ) (hc' : c' ∈ NR ψ)
    (k : ZMod p) (hk : k ≠ 0) : ev ψ k (conv c c') = 0 := by
  rw [ev_conv]
  by_cases hs : IsSquare k
  · rw [hc k hk hs, zero_mul]
  · rw [hc' k hk hs, mul_zero]

theorem natCast_odd_prime (hp : p ≠ 2) : (p : K) = 1 := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_one, CharP.cast_eq_zero, zero_mul, zero_add]

/-- A word whose transform vanishes at every nonzero frequency is constant, equal to its sum. -/
theorem const_of_ev {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) {f : ZMod p → ZMod 2}
    (hf : ∀ k : ZMod p, k ≠ 0 → ev ψ k f = 0) (z : ZMod p) : cast2 K (f z) = ev ψ 0 f := by
  classical
  have key : ∑ k, ev ψ k f * ψ (-(k * z)) = (p : K) * cast2 K (f z) := by
    unfold ev
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ x : ZMod p, ∑ k, cast2 K (f x) * ψ (k * x) * ψ (-(k * z)) =
        cast2 K (f x) * ∑ k, ψ (k * (x - z)) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
    simp_rw [this]
    rw [Fintype.sum_eq_single z (fun x hx => by
        rw [AddChar.sum_mulShift _ hψ, if_neg (sub_ne_zero.mpr hx), Nat.cast_zero, mul_zero]),
      AddChar.sum_mulShift _ hψ, if_pos (sub_self z), ZMod.card, mul_comm]
  rw [Fintype.sum_eq_single 0 (fun k hk => by rw [hf k hk, zero_mul])] at key
  rw [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, natCast_odd_prime hp, one_mul] at key
  exact key.symm

theorem ev_zero (ψ : AddChar (ZMod p) K) (c : ZMod p → ZMod 2) : ev ψ 0 c = cast2 K (∑ x, c x) := by
  simp [ev, map_sum]

theorem ZMod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

theorem sum_eq_wt (c : ZMod p → ZMod 2) : ∑ x, c x = (wt c : ZMod 2) := by
  classical
  unfold wt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : c x = 0
  · simp [h]
  · simp [ZMod2_eq_one_of_ne_zero h]

/-- The multiplier argument: for `c` in the code with odd weight and `n` a nonsquare, `c * (c ∘ n⁻¹)` is all ones. -/
theorem conv_mult_eq_one {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) {c : ZMod p → ZMod 2}
    (hc : c ∈ QR ψ) (hodd : Odd (wt c)) {n : ZMod p} (hn : ¬IsSquare n) (z : ZMod p) :
    conv c (mult n c) z = 1 := by
  have hn0 : n ≠ 0 := fun h => hn (h ▸ IsSquare.zero)
  have h := const_of_ev hψ hp (conv_ev_zero hc (mult_mem_NR hn hc)) z
  have h1 : (∑ x, c x) = 1 := by
    rw [sum_eq_wt]; exact (ZMod.natCast_eq_one_iff_odd).mpr hodd
  rw [ev_conv, ev_mult ψ 0 hn0, zero_mul, ev_zero, h1, map_one, one_mul] at h
  exact (cast2 K).injective (by rw [h, map_one])

theorem wt_mult {n : ZMod p} (hn : n ≠ 0) (c : ZMod p → ZMod 2) : wt (mult n c) = wt c := by
  unfold wt mult
  refine Finset.card_bij' (fun x _ => n⁻¹ * x) (fun y _ => n * y) ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · intro x _; rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · intro y _; rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Counting: if the cyclic product of `c` and `c'` is nonzero everywhere, `p ≤ wt c · wt c'`. -/
theorem le_wt_mul_wt {c c' : ZMod p → ZMod 2} (h : ∀ z, conv c c' z ≠ 0) : p ≤ wt c * wt c' := by
  classical
  have hsub : (univ : Finset (ZMod p)) ⊆ ((univ.filter fun x => c x ≠ 0) ×ˢ
      (univ.filter fun x => c' x ≠ 0)).image (fun q => q.1 + q.2) := by
    intro z _
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h z)
    refine Finset.mem_image.mpr ⟨(x, z - x), ?_, by simp⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [Finset.card_univ, ZMod.card, Finset.card_product] at this

/-- **The square-root bound.** Every odd-weight word of the quadratic-residue code has `p ≤ wt c ²`. -/
theorem sqrt_bound {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) {c : ZMod p → ZMod 2}
    (hc : c ∈ QR ψ) (hodd : Odd (wt c)) : p ≤ wt c ^ 2 := by
  have hns : ∃ n : ZMod p, ¬IsSquare n := FiniteField.exists_nonsquare (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, hn⟩ := hns
  have hn0 : n ≠ 0 := fun h => hn (h ▸ IsSquare.zero)
  have := le_wt_mul_wt (fun z => by rw [conv_mult_eq_one hψ hp hc hodd hn z]; exact one_ne_zero)
  rwa [wt_mult hn0, ← sq] at this

/-- **The sharper bound** when `−1` is a nonsquare (`p ≡ 3 mod 4`, in particular `p ≡ −1 mod 8`):
`p + wt c ≤ wt c ² + 1`. -/
theorem sqrt_bound_sharp {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) {c : ZMod p → ZMod 2}
    (hc : c ∈ QR ψ) (hodd : Odd (wt c)) (hm1 : ¬IsSquare (-1 : ZMod p)) : p + wt c ≤ wt c ^ 2 + 1 := by
  classical
  set S := univ.filter fun x => c x ≠ 0
  have hS : S.card = wt c := rfl
  have hsub : (univ.erase (0 : ZMod p)) ⊆ S.offDiag.image (fun q => q.1 - q.2) := by
    intro z hz
    have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
    have h1 := conv_mult_eq_one hψ hp hc hodd hm1 z
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : conv c (mult (-1) c) z ≠ 0)
    have e : (-1 : ZMod p)⁻¹ * (z - x) = x - z := by rw [inv_neg, inv_one]; ring
    have hx2 : c (x - z) ≠ 0 := by have := right_ne_zero_of_mul hx; rwa [mult, e] at this
    refine Finset.mem_image.mpr ⟨(x, x - z), ?_, by ring⟩
    simp only [Finset.mem_offDiag, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨left_ne_zero_of_mul hx, hx2, fun h => hz0 (by linear_combination h)⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Finset.offDiag_card, hS] at h
  have hw : 1 ≤ wt c := hodd.pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have : wt c ≤ wt c * wt c := Nat.le_mul_self _
  rw [sq]; omega

/-- The all-ones word lies in the code and has odd weight `p`, so the code has odd-weight words. -/
theorem ones_mem_QR {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) : (ones : ZMod p → ZMod 2) ∈ QR ψ := by
  classical
  intro k hk _
  have h := AddChar.sum_mulShift k hψ
  rw [if_neg hk] at h
  simp only [ev, ones, map_one, one_mul]
  simpa [mul_comm] using h

theorem wt_ones : wt (ones : ZMod p → ZMod 2) = p := by
  simp [wt, ones, ZMod.card]

theorem exists_odd_word {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) :
    ∃ d, ∃ c ∈ QR ψ, Odd (wt c) ∧ wt c = d :=
  ⟨p, ones, ones_mem_QR hψ, by rw [wt_ones]; exact (Fact.out : p.Prime).odd_of_ne_two hp, wt_ones⟩

/-- The minimum odd weight of the code. -/
noncomputable def dOdd {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) : ℕ :=
  by classical exact Nat.find (exists_odd_word hψ hp)

theorem dOdd_spec {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) :
    ∃ c ∈ QR ψ, Odd (wt c) ∧ wt c = dOdd hψ hp := by
  classical exact Nat.find_spec (exists_odd_word hψ hp)

/-- The minimum odd weight `d` of the quadratic-residue code satisfies `p ≤ d²`. -/
theorem sq_dOdd {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) : p ≤ dOdd hψ hp ^ 2 := by
  obtain ⟨c, hc, hodd, he⟩ := dOdd_spec hψ hp
  exact he ▸ sqrt_bound hψ hp hc hodd

/-! ## 3. At 7 and 23, from the sealed codes -/

theorem wt_succ (n w : ℕ) : RH.TwoSheets.wt n w + (if w.testBit n then 1 else 0) = RH.TwoSheets.wt (n + 1) w := by
  unfold RH.TwoSheets.wt
  rw [List.range_succ, List.filter_append, List.length_append]
  split_ifs with h <;> simp [h]

/-- Every nonzero word of the extended quadratic-residue code mod 23 has weight at least 8 (from `golay_weights`). -/
theorem golay_min_ext : ∀ w ∈ RH.TwoSheets.golayWords, RH.TwoSheets.wt 24 w ≠ 0 → 8 ≤ RH.TwoSheets.wt 24 w := by
  intro w hw h0
  have h := RH.TwoSheets.golay_weights w hw
  rw [RH.TwoSheets.card_supp] at h
  omega

/-- Punctured at `∞`: every nonzero word of the quadratic-residue code mod 23 has weight at least 7. -/
theorem golay_min : ∀ w ∈ RH.TwoSheets.golayWords, RH.TwoSheets.wt 23 w ≠ 0 → 7 ≤ RH.TwoSheets.wt 23 w := by
  intro w hw h0
  have hs : RH.TwoSheets.wt 23 w + (if w.testBit 23 then 1 else 0) = RH.TwoSheets.wt 24 w := wt_succ 23 w
  have h8 := golay_min_ext w hw (by split_ifs at hs <;> omega)
  split_ifs at hs <;> omega

/-- The weight 7 occurs. -/
theorem golay_seven : ∃ w ∈ RH.TwoSheets.golayWords, RH.TwoSheets.wt 23 w = 7 := by
  decide +kernel

/-- The square-root bound at 23: `d = 7`, `23 ≤ 7²` and `23 + 7 ≤ 7² + 1`. -/
theorem golay_sqrt_bound : (∀ w ∈ RH.TwoSheets.golayWords, RH.TwoSheets.wt 23 w ≠ 0 →
      23 ≤ RH.TwoSheets.wt 23 w ^ 2 ∧ 23 + RH.TwoSheets.wt 23 w ≤ RH.TwoSheets.wt 23 w ^ 2 + 1) ∧
    23 ≤ 7 ^ 2 ∧ 23 + 7 ≤ 7 ^ 2 + 1 := by
  refine ⟨fun w hw h0 => ?_, by norm_num, by norm_num⟩
  have h := golay_min w hw h0
  constructor <;> nlinarith

/-- Every nonzero word of the extended quadratic-residue code mod 7 has weight at least 4 (from `qr7_weights`). -/
theorem qr7_min_ext : ∀ w ∈ RH.TwoSheets.qr7Words, RH.TwoSheets.wt 8 w ≠ 0 → 4 ≤ RH.TwoSheets.wt 8 w := by
  intro w hw h0
  have h := RH.TwoSheets.qr7_weights w hw
  rw [RH.TwoSheets.card_supp] at h
  omega

theorem qr7_min : ∀ w ∈ RH.TwoSheets.qr7Words, RH.TwoSheets.wt 7 w ≠ 0 → 3 ≤ RH.TwoSheets.wt 7 w := by
  intro w hw h0
  have hs : RH.TwoSheets.wt 7 w + (if w.testBit 7 then 1 else 0) = RH.TwoSheets.wt 8 w := wt_succ 7 w
  have h4 := qr7_min_ext w hw (by split_ifs at hs <;> omega)
  split_ifs at hs <;> omega

theorem qr7_three : ∃ w ∈ RH.TwoSheets.qr7Words, RH.TwoSheets.wt 7 w = 3 := by
  decide +kernel

/-- The square-root bound at 7: `d = 3`, `7 ≤ 3²` and the sharp form with equality, `7 + 3 = 3² + 1`. -/
theorem qr7_sqrt_bound : (∀ w ∈ RH.TwoSheets.qr7Words, RH.TwoSheets.wt 7 w ≠ 0 →
      7 ≤ RH.TwoSheets.wt 7 w ^ 2 ∧ 7 + RH.TwoSheets.wt 7 w ≤ RH.TwoSheets.wt 7 w ^ 2 + 1) ∧
    7 ≤ 3 ^ 2 ∧ 7 + 3 = 3 ^ 2 + 1 := by
  refine ⟨fun w hw h0 => ?_, by norm_num, by norm_num⟩
  have h := qr7_min w hw h0
  constructor <;> nlinarith

/-! ## 4. The multiplicity hook -/

/-- The hook: `m` is at least `√p` (what the square-root bound gives) and at most `p^{1/2+ε/2}`. -/
def CodeMultiplicity (p : ℕ) (ε : ℝ) (m : ℕ) : Prop :=
  p ≤ m ^ 2 ∧ (m : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)

/-- An `m` on the hook meets the multiplicity window of `SizeWindows` at `x = p`:
`p^{1/2−ε} ≤ m ≤ p^{1/2+ε/2}`. -/
theorem window_of_codeMultiplicity {p : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hp : 1 ≤ p) {m : ℕ}
    (h : CodeMultiplicity p ε m) :
    (p : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ m ∧ (m : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := by
  refine ⟨?_, h.2⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  calc (p : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ = Real.sqrt p := (Real.sqrt_eq_rpow _).symm
    _ ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast h.1)
    _ = m := Real.sqrt_sq (Nat.cast_nonneg _)

/-- The code's minimum odd weight is on the hook as soon as it is at most `p^{1/2+ε/2}`; then it meets the
multiplicity window at `x = p`. The lower half is the square-root bound; the upper half is the named input. -/
theorem dOdd_window {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive) (hp : p ≠ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hup : (dOdd hψ hp : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2 + ε / 2)) :
    (p : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ dOdd hψ hp ∧ (dOdd hψ hp : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) :=
  window_of_codeMultiplicity hε (Fact.out : p.Prime).one_lt.le ⟨sq_dOdd hψ hp, hup⟩

end RH.CyclicCode
