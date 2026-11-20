import Vendor.Whole.Nov20.GzDoor
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.IntegralDomain

/-!
# LettersCharacters — the prime letters with holonomy, as Dirichlet characters, under the Riesz weight

The dictionary: a letter is a prime `p` of energy `log p`; the letter wound `k` times is `p^k`, of weight `Λ(p^k) = log p`;
the holonomy of a letter is `χ(p)`, of a word `n` it is `χ(n)`; the class of a word is `n mod N`; flat links are the
trivial character. Under the Riesz weight `(x/n − 1)` of `RH.GzDoor.Sz`:

* `Schi χ x = Σ_{n ≤ x} Λ(n) χ(n) (x/n − 1)`, the twisted Riesz sum; `Schi_one`: at the trivial character of modulus `1`
  it is `Sz x`.
* `re_Schi_le`, `neg_Sz_le_re_Schi`: `−Sz x ≤ Re Schi χ x ≤ Sz x` (each word's holonomy has modulus at most one), so the
  inert count `Sz x − Re Schi χ x` and the split count `Sz x + Re Schi χ x` are nonnegative.
* Coins (a real character: heads `χ(p) = 1`, tails `χ(p) = −1` on each prime letter, `0` on the ramified ones):
  `coin_memory` (`χ(p^k) = χ(p)^k`: the coin remembers), `tails_winding`, `heads_winding`; `Schi_eq_heads_sub_tails`,
  `Sz_eq_heads_add_tails`, `Sz_sub_re_Schi` (`= 2T + R`), `Sz_add_re_Schi` (`= 2H + R`): the two counts above are the
  tails and the heads; `tails_eq_odd_windings`: the tails are the odd windings of the tails letters.
* Two coins: `four_pairCount` (the four flip-pair counts in the four twisted sums), `Gsig_eq`
  (`Schi 1 + Schi ψ − Schi χ − Schi (χψ) = 4 · #(χ tails, ψ heads)`).
* `classCount_eq`: the count of the words in one unit class `a` is `(1/φ(N)) Σ_χ χ(a⁻¹) Schi χ x`.
* `weightCount_eq`: a class weight `w` on `(ZMod N)ˣ` gives `Σ_χ ŵ(χ) Schi χ x`.
* `subgroupCount_eq`, `subgroupCount_eq_re`: the count of the words whose class lies in a subgroup `H` is
  `(|H|/φ(N)) Σ_{χ trivial on H} Schi χ x`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.LettersCharacters

open scoped ArithmeticFunction
open RH.GzDoor

variable {N : ℕ}

/-! ## The twisted Riesz sum -/

/-- `Schi χ x = Σ_{1 ≤ n ≤ x} Λ(n) χ(n) (x/n − 1)`: the Riesz count of the words with their holonomy `χ(n)`. On the
proof path it is the character-twisted sum whose combinations over a family of characters feed the Landau door. -/
def Schi (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)

/-- At the trivial character of modulus `1` the twisted sum is `Sz x`: flat links give the untwisted Riesz sum of the
Guinand–Weil door. -/
theorem Schi_one (x : ℝ) : Schi (1 : DirichletCharacter ℂ 1) x = (Sz x : ℂ) := by
  unfold Schi Sz
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]

/-- On `1 ≤ n ≤ x` the Riesz weight `x/n − 1` is nonnegative. -/
theorem weight_nonneg {x : ℝ} {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) : 0 ≤ x / n - 1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hx0 : (0 : ℝ) ≤ x := by
    by_contra h
    push Not at h
    rw [Nat.floor_eq_zero.2 (by linarith)] at h2
    omega
  have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast h2) (Nat.floor_le hx0)
  rw [sub_nonneg, le_div_iff₀ hn0, one_mul]
  exact hnx

/-- The real part of one word's term is `Λ(n)(x/n − 1) Re χ(n)`. -/
theorem re_term (χ : DirichletCharacter ℂ N) (x : ℝ) (n : ℕ) :
    ((Λ n : ℂ) * χ (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)).re
      = (Λ n : ℝ) * (x / n - 1) * (χ (n : ZMod N)).re := by
  rw [mul_comm ((Λ n : ℂ)), mul_assoc, ← Complex.ofReal_mul, Complex.re_mul_ofReal]
  ring

/-- `Re Schi χ x = Σ_{n ≤ x} Λ(n)(x/n − 1) Re χ(n)`. -/
theorem re_Schi (χ : DirichletCharacter ℂ N) (x : ℝ) :
    (Schi χ x).re = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (x / n - 1) * (χ (n : ZMod N)).re := by
  unfold Schi
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ => re_term χ x n

/-- **The diamagnetic inequality for letters**: `Re Schi χ x ≤ Sz x`. It is `re_trace_phased_pow_le` (flat links
maximise every closed-walk sum) for the prime letters: each word carries the holonomy `χ(n)` of modulus at most one;
on the proof path it bounds every twisted count by the untwisted one. -/
theorem re_Schi_le (χ : DirichletCharacter ℂ N) (x : ℝ) : (Schi χ x).re ≤ Sz x := by
  rw [re_Schi]
  unfold Sz
  refine Finset.sum_le_sum fun n hn => ?_
  have hw := weight_nonneg hn
  have hre : (χ (n : ZMod N)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have := mul_le_mul_of_nonneg_left hre (mul_nonneg hΛ hw)
  simpa using this

/-- `−Sz x ≤ Re Schi χ x`: the twisted count is bounded below by minus the untwisted one; on the proof path it is the
other half of the diamagnetic pair. -/
theorem neg_Sz_le_re_Schi (χ : DirichletCharacter ℂ N) (x : ℝ) : -Sz x ≤ (Schi χ x).re := by
  rw [re_Schi]
  unfold Sz
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hw := weight_nonneg hn
  have hre : -1 ≤ (χ (n : ZMod N)).re := by
    have := (Complex.abs_re_le_norm (χ (n : ZMod N))).trans (DirichletCharacter.norm_le_one χ _)
    linarith [neg_abs_le (χ (n : ZMod N)).re]
  have hΛ : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have := mul_le_mul_of_nonneg_left hre (mul_nonneg hΛ hw)
  linarith

/-- **The inert count is nonnegative**: `0 ≤ Sz x − Re Schi χ x = Σ_{n ≤ x} Λ(n)(x/n − 1)(1 − Re χ(n))`, the words
with nontrivial holonomy weighted by `1 − Re χ(n)`; on the proof path it is the index pair `Tr Bᵏ − Re Tr B_Aᵏ ≥ 0`
for the prime letters. -/
theorem inertCount_nonneg (χ : DirichletCharacter ℂ N) (x : ℝ) : 0 ≤ Sz x - (Schi χ x).re :=
  sub_nonneg.2 (re_Schi_le χ x)

/-- `0 ≤ Sz x + Re Schi χ x = Σ_{n ≤ x} Λ(n)(x/n − 1)(1 + Re χ(n))`, the Riesz count of the closed lifts of the
double cover; on the proof path it is the split-count half of the diamagnetic pair. -/
theorem splitCount_nonneg (χ : DirichletCharacter ℂ N) (x : ℝ) : 0 ≤ Sz x + (Schi χ x).re := by
  linarith [neg_Sz_le_re_Schi χ x]

/-! ## Coins: a real character is a coin on each prime letter -/

/-- `χ` is a **coin**: on every unit of `ZMod N` it is heads (`1`) or tails (`−1`); off the units (the ramified letters)
it is `0`. A real Dirichlet character. On the proof path it is the two-sided holonomy whose counts split into heads and
tails. -/
def IsCoin (χ : DirichletCharacter ℂ N) : Prop := ∀ a : ZMod N, IsUnit a → χ a = 1 ∨ χ a = -1

/-- A character of order dividing two is a coin. -/
theorem isCoin_of_sq_eq_one {χ : DirichletCharacter ℂ N} (h : χ ^ 2 = 1) : IsCoin χ := by
  intro a ha
  have h2 : χ a * χ a = 1 := by
    have := congrArg (fun φ : DirichletCharacter ℂ N => φ a) h
    simpa [pow_two, MulChar.mul_apply, MulChar.one_apply ha] using this
  exact mul_self_eq_one_iff.1 h2

/-- Every word of a coin is heads, tails, or ramified (`0`). -/
theorem coin_trichotomy {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (a : ZMod N) :
    χ a = 1 ∨ χ a = -1 ∨ χ a = 0 := by
  by_cases ha : IsUnit a
  · rcases hχ a ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (MulChar.map_nonunit χ ha))

/-- **The coin remembers**: the `k`-th winding of a letter carries `χ(p^k) = χ(p)^k`. On the proof path it is why a
coin's count of a prime power is fixed by the letter's one flip. -/
theorem coin_memory (χ : DirichletCharacter ℂ N) (p k : ℕ) :
    χ ((p ^ k : ℕ) : ZMod N) = χ (p : ZMod N) ^ k := by
  rw [Nat.cast_pow, map_pow]

/-- On a tails letter the windings alternate: `χ(p) = −1 ⇒ χ(p^k) = (−1)^k`. -/
theorem tails_winding (χ : DirichletCharacter ℂ N) {p : ℕ} (h : χ (p : ZMod N) = -1) (k : ℕ) :
    χ ((p ^ k : ℕ) : ZMod N) = (-1) ^ k := by
  rw [coin_memory, h]

/-- On a heads letter every winding is heads: `χ(p) = 1 ⇒ χ(p^k) = 1`. -/
theorem heads_winding (χ : DirichletCharacter ℂ N) {p : ℕ} (h : χ (p : ZMod N) = 1) (k : ℕ) :
    χ ((p ^ k : ℕ) : ZMod N) = 1 := by
  rw [coin_memory, h, one_pow]

/-- The heads count `H x = Σ_{n ≤ x, χ(n) = 1} Λ(n)(x/n − 1)`. -/
def heads (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = 1), (Λ n : ℝ) * (x / n - 1)

/-- The tails count `T x = Σ_{n ≤ x, χ(n) = −1} Λ(n)(x/n − 1)`. -/
def tails (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = -1), (Λ n : ℝ) * (x / n - 1)

/-- The ramified count `Σ_{n ≤ x, χ(n) = 0} Λ(n)(x/n − 1)`: the words sharing a letter with the modulus. -/
def ramified (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = 0), (Λ n : ℝ) * (x / n - 1)

/-- **Heads minus tails**: for a coin, `Schi χ x = H x − T x`. On the proof path it reads the twisted Riesz sum of a
real character as the difference of its two flip counts. -/
theorem Schi_eq_heads_sub_tails {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Schi χ x = ((heads χ x - tails χ x : ℝ) : ℂ) := by
  unfold Schi heads tails
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases coin_trichotomy hχ (n : ZMod N) with h | h | h <;> norm_num [h]

/-- **Heads plus tails plus ramified**: `Sz x = H x + T x + R x`. -/
theorem Sz_eq_heads_add_tails {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Sz x = heads χ x + tails χ x + ramified χ x := by
  unfold Sz heads tails ramified
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases coin_trichotomy hχ (n : ZMod N) with h | h | h <;> norm_num [h]

/-- **The inert count is the tails**: for a coin, `Sz x − Re Schi χ x = 2 T x + R x`. On the proof path it names the
nonnegative count of `inertCount_nonneg`: twice the tails plus the ramified letters. -/
theorem Sz_sub_re_Schi {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Sz x - (Schi χ x).re = 2 * tails χ x + ramified χ x := by
  rw [Schi_eq_heads_sub_tails hχ, Complex.ofReal_re, Sz_eq_heads_add_tails hχ]; ring

/-- **The split count is the heads**: for a coin, `Sz x + Re Schi χ x = 2 H x + R x`. -/
theorem Sz_add_re_Schi {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    Sz x + (Schi χ x).re = 2 * heads χ x + ramified χ x := by
  rw [Schi_eq_heads_sub_tails hχ, Complex.ofReal_re, Sz_eq_heads_add_tails hχ]; ring

/-- A winding `p^k` (`k ≥ 1`) of a coin is tails exactly when the letter is tails and the winding is odd. -/
theorem tails_pow_iff {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) {p k : ℕ} (hk : 0 < k) :
    χ ((p ^ k : ℕ) : ZMod N) = -1 ↔ χ (p : ZMod N) = -1 ∧ Odd k := by
  rw [coin_memory]
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rcases coin_trichotomy hχ (p : ZMod N) with h | h | h
  · rw [h, one_pow]; constructor
    · intro h'; exact absurd h'.symm hne
    · rintro ⟨h', _⟩; exact absurd h' (Ne.symm hne)
  · rw [h, neg_one_pow_eq_neg_one_iff_odd hne]; simp
  · rw [h, zero_pow hk.ne']; constructor
    · intro h'; norm_num at h'
    · rintro ⟨h', _⟩; norm_num at h'

open Classical in
/-- **The tails see only odd windings of tails letters**: `T x = Σ_{n = p^k ≤ x, χ(p) = −1, k odd} Λ(n)(x/n − 1)`, each
term `log p · (x/p^k − 1)` (`Λ(p^k) = log p`). On the proof path it is the outside tree's `askP`: the windings whose
flip lands outside the heads class. -/
theorem tails_eq_odd_windings {χ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (x : ℝ) :
    tails χ x = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ => ∃ p k : ℕ, p.Prime ∧ χ (p : ZMod N) = -1 ∧ Odd k ∧ p ^ k = n),
      (Λ n : ℝ) * (x / n - 1) := by
  classical
  unfold tails
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hΛ : (Λ n : ℝ) = 0
  · simp [hΛ]
  · have hiff : χ (n : ZMod N) = -1 ↔
        ∃ p k : ℕ, p.Prime ∧ χ (p : ZMod N) = -1 ∧ Odd k ∧ p ^ k = n := by
      constructor
      · intro hn
        obtain ⟨p, k, hp, hk, rfl⟩ :=
          (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
        obtain ⟨h1, h2⟩ := (tails_pow_iff hχ hk).1 hn
        exact ⟨p, k, hp, h1, h2, rfl⟩
      · rintro ⟨p, k, _, h1, h2, rfl⟩
        exact (tails_pow_iff hχ h2.pos).2 ⟨h1, h2⟩
    by_cases hn : χ (n : ZMod N) = -1
    · rw [if_pos hn, if_pos (hiff.1 hn)]
    · rw [if_neg hn, if_neg (mt hiff.2 hn)]

/-- The weight of one letter-winding: `Λ(p^k) = log p` for a prime `p` and `k ≥ 1`. -/
theorem vonMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : (Λ (p ^ k) : ℝ) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]

/-! ## Two coins -/

/-- The count of the words with flips `(s, t)` under the two coins `(χ, ψ)`:
`Σ_{n ≤ x, χ(n) = s, ψ(n) = t} Λ(n)(x/n − 1)`. -/
def pairCount (χ ψ : DirichletCharacter ℂ N) (s t : ℂ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => χ (n : ZMod N) = s ∧ ψ (n : ZMod N) = t),
    (Λ n : ℝ) * (x / n - 1)

/-- **The four class counts of two coins**: for flips `s, t ∈ {1, −1}`,
`4 · #(χ = s, ψ = t) = Schi 1 + s Schi χ + t Schi ψ + s t Schi (χψ)` (the trivial character of modulus `N`, so the
ramified letters drop out exactly). On the proof path it is the outside tree's two-coin group `E0` read on our letters. -/
theorem four_pairCount {χ ψ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (hψ : IsCoin ψ) {s t : ℂ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (x : ℝ) :
    4 * (pairCount χ ψ s t x : ℂ)
      = Schi (1 : DirichletCharacter ℂ N) x + s * Schi χ x + t * Schi ψ x + s * t * Schi (χ * ψ) x := by
  classical
  unfold pairCount Schi
  rw [Finset.sum_filter]
  push_cast
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MulChar.mul_apply]
  by_cases hu : IsUnit (n : ZMod N)
  · rw [MulChar.one_apply hu]
    rcases hχ _ hu with h1 | h1 <;> rcases hψ _ hu with h2 | h2 <;>
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [h1, h2] <;> ring
  · have h1 := MulChar.map_nonunit χ hu
    have h2 := MulChar.map_nonunit ψ hu
    simp only [h1, h2, MulChar.map_nonunit (1 : DirichletCharacter ℂ N) hu]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

/-- **The outside tree's `Gsig` on our letters**: `Schi 1 + Schi ψ − Schi χ − Schi (χψ) = 4 · #(χ tails, ψ heads)`. On
the proof path it is the signed combination whose positivity the outside tree's sign step reads. -/
theorem Gsig_eq {χ ψ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (hψ : IsCoin ψ) (x : ℝ) :
    Schi (1 : DirichletCharacter ℂ N) x + Schi ψ x - Schi χ x - Schi (χ * ψ) x = 4 * (pairCount χ ψ (-1) 1 x : ℂ) := by
  rw [four_pairCount hχ hψ (Or.inr rfl) (Or.inl rfl)]; ring

/-! ## Class counts by orthogonality -/

/-- The Riesz count of the words in the class `a`: `Σ_{n ≤ x, n ≡ a (mod N)} Λ(n)(x/n − 1)`. On the proof path it is
the count of the letters with one given holonomy class, which orthogonality expands in the twisted sums. -/
def classCount (a : ZMod N) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ZMod N) = a), (Λ n : ℝ) * (x / n - 1)

/-- The class count as a sum over all words with the class indicator. -/
theorem classCount_eq_sum (a : ZMod N) (x : ℝ) :
    (classCount a x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if a = (n : ZMod N) then (Λ n : ℂ) * ((x / n - 1 : ℝ) : ℂ) else 0 := by
  unfold classCount
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : (n : ZMod N) = a
  · rw [if_pos h, if_pos h.symm]; push_cast; ring
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- **Class counts by orthogonality**: for a unit `a` of `ZMod N`,
`Σ_{n ≤ x, n ≡ a} Λ(n)(x/n − 1) = (1/φ(N)) Σ_χ χ(a⁻¹) Schi χ x`. On the proof path it writes the count of one class of
letters as a combination of the twisted Riesz sums. -/
theorem classCount_eq [NeZero N] {a : ZMod N} (ha : IsUnit a) (x : ℝ) :
    (classCount a x : ℂ)
      = (1 / (N.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * Schi χ x := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_neZero N)).ne'
  rw [classCount_eq_sum]
  unfold Schi
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hterm : ∀ χ : DirichletCharacter ℂ N,
      1 / (N.totient : ℂ) * (χ a⁻¹ * ((Λ n : ℂ) * χ (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)))
        = (1 / (N.totient : ℂ) * ((Λ n : ℂ) * ((x / n - 1 : ℝ) : ℂ))) * (χ a⁻¹ * χ (n : ZMod N)) := by
    intro χ; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  split_ifs
  · field_simp
  · simp

/-! ## Class weights -/

section Weights

variable [NeZero N]

open Classical in
/-- A class weight `w` on `(ZMod N)ˣ` extended by `0` to the non-units of `ZMod N`. -/
def wExt (w : (ZMod N)ˣ → ℂ) (b : ZMod N) : ℂ := if h : IsUnit b then w h.unit else 0

/-- The extended weight is the sum of `w` over the units equal to `b`. -/
theorem wExt_eq_sum (w : (ZMod N)ˣ → ℂ) (b : ZMod N) :
    wExt w b = ∑ a : (ZMod N)ˣ, if (a : ZMod N) = b then w a else 0 := by
  unfold wExt
  split_ifs with h
  · rw [Finset.sum_eq_single h.unit]
    · rw [if_pos (IsUnit.unit_spec h)]
    · intro a _ hne
      rw [if_neg]
      intro hab
      exact hne (Units.ext (hab.trans (IsUnit.unit_spec h).symm))
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro hab
    exact h (hab ▸ a.isUnit)

/-- The weighted Riesz count `Σ_{n ≤ x} Λ(n) w(n mod N) (x/n − 1)`, the words prime to `N` weighted by their class
(the others carry weight `0`). On the proof path it is the general class-weighted count of the letters. -/
def weightCount (w : (ZMod N)ˣ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * wExt w (n : ZMod N) * ((x / n - 1 : ℝ) : ℂ)

/-- The character transform of a class weight: `ŵ(χ) = (1/φ(N)) Σ_a w(a) χ(a⁻¹)`. -/
def hat (w : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) : ℂ :=
  (1 / (N.totient : ℂ)) * ∑ a : (ZMod N)ˣ, w a * χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N)

/-- The weighted count is the sum of `w` against the class counts. -/
theorem weightCount_eq_sum_classCount (w : (ZMod N)ˣ → ℂ) (x : ℝ) :
    weightCount w x = ∑ a : (ZMod N)ˣ, w a * (classCount (a : ZMod N) x : ℂ) := by
  unfold weightCount
  simp_rw [classCount_eq_sum, wExt_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases h : (a : ZMod N) = n
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h]; ring

/-- **A class weight in characters**: `Σ_{n ≤ x} Λ(n) w(n) (x/n − 1) = Σ_χ ŵ(χ) Schi χ x`. On the proof path it turns
any class-weighted count of the letters into a combination of the twisted Riesz sums with coefficients `ŵ(χ)`. -/
theorem weightCount_eq (w : (ZMod N)ˣ → ℂ) (x : ℝ) :
    weightCount w x = ∑ χ : DirichletCharacter ℂ N, hat w χ * Schi χ x := by
  rw [weightCount_eq_sum_classCount]
  simp_rw [classCount_eq (Units.isUnit _), ZMod.inv_coe_unit]
  unfold hat
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ## Subgroups: the split letters -/

/-- `χ` is trivial on the subgroup `H`: `χ(u) = 1` for every `u ∈ H`, i.e. `χ` factors through `(ZMod N)ˣ ⧸ H`. -/
def TrivialOn (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ u ∈ H, χ (u : ZMod N) = 1

open Classical in
/-- The class weight of a subgroup `H`: `1` on `H`, `0` off it. -/
def ind (H : Subgroup (ZMod N)ˣ) (a : (ZMod N)ˣ) : ℂ := if a ∈ H then 1 else 0

/-- `χ ∘ inv` restricted to `H`, as a monoid hom `H →* ℂ`. -/
def resInv (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : H →* ℂ where
  toFun h := χ (((h : (ZMod N)ˣ)⁻¹ : (ZMod N)ˣ) : ZMod N)
  map_one' := by simp
  map_mul' h k := by
    simp only [Subgroup.coe_mul, mul_inv, Units.val_mul, map_mul]

omit [NeZero N] in
theorem resInv_eq_one_iff (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    resInv H χ = 1 ↔ TrivialOn H χ := by
  constructor
  · intro h u hu
    have := DFunLike.congr_fun h ⟨u⁻¹, H.inv_mem hu⟩
    simpa [resInv] using this
  · intro h
    ext k
    simpa [resInv] using h _ (H.inv_mem k.2)

open Classical in
/-- **The transform of a subgroup's weight**: `ŵ(χ) = |H|/φ(N)` if `χ` is trivial on `H`, and `0` otherwise (the sum
of a nontrivial character over the finite group `H` vanishes). On the proof path it makes the split count a combination
of twisted sums with equal nonnegative coefficients. -/
theorem hat_ind (H : Subgroup (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    hat (ind H) χ = if TrivialOn H χ then (Nat.card H : ℂ) / (N.totient : ℂ) else 0 := by
  unfold hat ind
  have hsum : ∑ a : (ZMod N)ˣ, (if a ∈ H then (1 : ℂ) else 0) * χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N)
      = ∑ h : H, resInv H χ h := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun a => by simp) (fun a => χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N))
  rw [hsum, sum_hom_units, Nat.card_eq_fintype_card]
  by_cases h : TrivialOn H χ
  · rw [if_pos ((resInv_eq_one_iff H χ).2 h), if_pos h]; ring
  · rw [if_neg (mt (resInv_eq_one_iff H χ).1 h), if_neg h]; ring

open Classical in
/-- The Riesz count of the words whose class lies in `H`: `Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1)`. With `H` the kernel
of a quotient of `(ZMod N)ˣ` these are the words with trivial holonomy in the quotient (the split letters); on the proof
path it is the count a weighted-family Landau door takes as input. -/
def subgroupCount (H : Subgroup (ZMod N)ˣ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ u ∈ H, (u : ZMod N) = n), (Λ n : ℝ) * (x / n - 1)

open Classical in
theorem wExt_ind (H : Subgroup (ZMod N)ˣ) (b : ZMod N) :
    wExt (ind H) b = if ∃ u ∈ H, (u : ZMod N) = b then 1 else 0 := by
  classical
  unfold wExt ind
  by_cases hb : IsUnit b
  · rw [dif_pos hb]
    have : (hb.unit ∈ H) ↔ ∃ u ∈ H, (u : ZMod N) = b := by
      constructor
      · intro h; exact ⟨hb.unit, h, hb.unit_spec⟩
      · rintro ⟨u, hu, rfl⟩
        have : hb.unit = u := Units.ext hb.unit_spec
        rwa [this]
    by_cases h : hb.unit ∈ H
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (mt this.2 h)]
  · rw [dif_neg hb, if_neg]
    rintro ⟨u, _, rfl⟩
    exact hb u.isUnit

theorem subgroupCount_eq_weightCount (H : Subgroup (ZMod N)ˣ) (x : ℝ) :
    (subgroupCount H x : ℂ) = weightCount (ind H) x := by
  classical
  unfold subgroupCount weightCount
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [wExt_ind]
  by_cases h : ∃ u ∈ H, (u : ZMod N) = n
  · rw [if_pos h, if_pos h]; push_cast; ring
  · rw [if_neg h, if_neg h]; simp

open Classical in
/-- **The split count in characters**: for a subgroup `H` of `(ZMod N)ˣ`,
`Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1) = (|H|/φ(N)) Σ_{χ trivial on H} Schi χ x`. On the proof path it is the input of
the weighted-family Landau door: the count of the split letters is a combination of the twisted Riesz sums over the
characters of `(ZMod N)ˣ ⧸ H`, all with the same nonnegative weight. -/
theorem subgroupCount_eq (H : Subgroup (ZMod N)ˣ) (x : ℝ) :
    (subgroupCount H x : ℂ)
      = ((Nat.card H : ℂ) / (N.totient : ℂ))
          * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (TrivialOn H), Schi χ x := by
  rw [subgroupCount_eq_weightCount, weightCount_eq, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [hat_ind]
  split_ifs <;> ring

open Classical in
/-- The split count in characters, real form:
`Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1) = (|H|/φ(N)) Σ_{χ trivial on H} Re Schi χ x`. On the proof path it is the real
statement the weighted-family door reads, with weights `|H|/φ(N) ≥ 0`. -/
theorem subgroupCount_eq_re (H : Subgroup (ZMod N)ˣ) (x : ℝ) :
    subgroupCount H x
      = ((Nat.card H : ℝ) / (N.totient : ℝ))
          * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (TrivialOn H), (Schi χ x).re := by
  have h := congrArg Complex.re (subgroupCount_eq H x)
  rw [Complex.ofReal_re] at h
  rw [h, ← Complex.re_sum]
  have : ((Nat.card H : ℂ) / (N.totient : ℂ)) = (((Nat.card H : ℝ) / (N.totient : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

end Weights

#print axioms RH.LettersCharacters.Schi_one
#print axioms RH.LettersCharacters.weight_nonneg
#print axioms RH.LettersCharacters.re_term
#print axioms RH.LettersCharacters.re_Schi
#print axioms RH.LettersCharacters.re_Schi_le
#print axioms RH.LettersCharacters.neg_Sz_le_re_Schi
#print axioms RH.LettersCharacters.inertCount_nonneg
#print axioms RH.LettersCharacters.splitCount_nonneg
#print axioms RH.LettersCharacters.isCoin_of_sq_eq_one
#print axioms RH.LettersCharacters.coin_trichotomy
#print axioms RH.LettersCharacters.coin_memory
#print axioms RH.LettersCharacters.tails_winding
#print axioms RH.LettersCharacters.heads_winding
#print axioms RH.LettersCharacters.Schi_eq_heads_sub_tails
#print axioms RH.LettersCharacters.Sz_eq_heads_add_tails
#print axioms RH.LettersCharacters.Sz_sub_re_Schi
#print axioms RH.LettersCharacters.Sz_add_re_Schi
#print axioms RH.LettersCharacters.tails_pow_iff
#print axioms RH.LettersCharacters.tails_eq_odd_windings
#print axioms RH.LettersCharacters.vonMangoldt_prime_pow
#print axioms RH.LettersCharacters.four_pairCount
#print axioms RH.LettersCharacters.Gsig_eq
#print axioms RH.LettersCharacters.classCount_eq_sum
#print axioms RH.LettersCharacters.classCount_eq
#print axioms RH.LettersCharacters.wExt_eq_sum
#print axioms RH.LettersCharacters.weightCount_eq_sum_classCount
#print axioms RH.LettersCharacters.weightCount_eq
#print axioms RH.LettersCharacters.resInv_eq_one_iff
#print axioms RH.LettersCharacters.hat_ind
#print axioms RH.LettersCharacters.wExt_ind
#print axioms RH.LettersCharacters.subgroupCount_eq_weightCount
#print axioms RH.LettersCharacters.subgroupCount_eq
#print axioms RH.LettersCharacters.subgroupCount_eq_re
end RH.LettersCharacters
