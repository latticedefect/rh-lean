
/-! ## Coins: a real character is a coin on each prime letter -/

/-- `χ` is a **coin**: on every unit of `ZMod N` it is heads (`1`) or tails (`−1`); off the units (the ramified letters)
it is `0`. A real Dirichlet character. On the proof path it is the two-sided holonomy whose counts split into heads and
tails. -/
def IsCoin (χ : DirichletCharacter ℂ N) : Prop := ∀ a : ZMod N, IsUnit a → χ a = 1 ∨ χ a = -1

/-- A character of order dividing two is a coin. -/
theorem isCoin_of_sq_eq_one {χ : DirichletCharacter ℂ N} (h : χ ^ 2 = 1) : IsCoin χ := by
  intro a ha
  have h2 : χ a ^ 2 = 1 := by
    have := congrArg (fun φ : DirichletCharacter ℂ N => φ a) h
    simpa [pow_two, MulChar.mul_apply, MulChar.one_apply ha] using this
  exact sq_eq_one_iff_of_ne_zero (by norm_num) |>.1 h2 |>.imp id id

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
nonnegative count of item `inertCount_nonneg`: twice the tails plus the ramified letters. -/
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

/-- The tails count of one letter-winding: `Λ(p^k) = log p` for a prime `p` and `k ≥ 1`. -/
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
      = Schi 1 x + s * Schi χ x + t * Schi ψ x + s * t * Schi (χ * ψ) x := by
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
    rw [MulChar.map_nonunit _ hu, h1, h2]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

/-- **The outside tree's `Gsig` on our letters**: `Schi 1 + Schi ψ − Schi χ − Schi (χψ) = 4 · #(χ tails, ψ heads)`. On
the proof path it is the signed combination whose positivity the outside tree's sign step reads. -/
theorem Gsig_eq {χ ψ : DirichletCharacter ℂ N} (hχ : IsCoin χ) (hψ : IsCoin ψ) (x : ℝ) :
    Schi 1 x + Schi ψ x - Schi χ x - Schi (χ * ψ) x = 4 * (pairCount χ ψ (-1) 1 x : ℂ) := by
  rw [four_pairCount hχ hψ (Or.inr rfl) (Or.inl rfl)]; ring
