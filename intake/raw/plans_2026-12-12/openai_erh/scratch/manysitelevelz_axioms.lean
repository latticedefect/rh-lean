import OneSitePrice
import ManySitePrice

/-!
# Many-site LevelZ: each block's collapse survives the sum, up to `W(s) log n`

LevelZ's collapse (a) says `p^{mult p} ∣ Z` for one integer `Z`. As a price (`OneSitePrice.price_drop`), the `p`-adic price of
`Z` drops by `mult_p log p`. With many sites the auxiliary is a sum of blocks `Σ_i Z_i • U_i` on the sites `s`, and
`p^{m_i} ∣ Z_i` for each block. OpenAI's direct-sum law (`ManySitePrice`) gives:

- `manySite_drop`: at a prime `p`, if every unit block `U_i` is priced at most `B`, the `p`-adic price of the sum is at most
  `B − (min_i m_i) log p + W(s) log n`. The smallest collapse survives, at a cost of `W(s) log n`.
- `manySite_drop_singleton`: at one site, the sum is priced at most `B − (min_i m_i) log p`, with no loss. This is the
  one-site `price_drop` for a sum of blocks.
- `levelZ_manySite`: over a finite set `T` of primes, each with its own price, the total drop of the sum below `Σ_p B_p` is at
  least `Σ_p (min_i m_{i,p}) log p − |T| · W(s) log n`. This is the many-site form of LevelZ's arithmetic side
  `Σ mult_p log p ≤ Σ drop_p`.

The other side, the upper bound on the total drop (for one site the product formula, `total_drop_le`), is OpenAI's
`ArithmeticBound` for many sites, an open node in `ERHUnder.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

/-- At a prime `p`, for `Z ≠ 0` with `p^m ∣ Z` and `k ≤ m`: a tensor `U` priced at most `B` at a `p`-adic price has `Z • U`
priced at most `B − k log p`. -/
theorem smul_int_le (p : ℕ) [Fact p.Prime] {S : Type} (P : FlexPrice S (Rat.AbsoluteValue.padic p)) {X : Type}
    [Finite X] {L : Layout S X} {Z : ℤ} (hZ : Z ≠ 0) {m k : ℕ} (hm : (p : ℤ) ^ m ∣ Z) (hk : k ≤ m) (U : X → ℚ) (B : ℝ)
    (hU : P.val L U ≤ (B : WithBot ℝ)) :
    P.val L ((Z : ℚ) • U) ≤ ((B - (k : ℝ) * Real.log p : ℝ) : WithBot ℝ) := by
  rw [P.val_smul]
  have hv : Rat.AbsoluteValue.padic p (Z : ℚ) ≠ 0 :=
    (Rat.AbsoluteValue.padic p).ne_zero_iff.mpr (by exact_mod_cast hZ)
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hle : m ≤ padicValInt p Z := by
    rcases (padicValInt_dvd_iff m Z).mp hm with h | h
    · exact absurd h hZ
    · exact h
  have hlog : Real.log (Rat.AbsoluteValue.padic p (Z : ℚ)) ≤ -((k : ℝ) * Real.log p) := by
    rw [log_padic_int p hZ, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.trans hle) hp.le
  rw [logBot, if_neg hv]
  cases hu : P.val L U using WithBot.recBotCoe with
  | bot => simp
  | coe r =>
    rw [hu, WithBot.coe_le_coe] at hU
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    linarith

/-- A sum of blocks `Σ_i Z_i • U_i` on nonempty sites `s`, with every `Z_i ≠ 0` and some `U_i ≠ 0`, is a nonzero tensor. -/
theorem sum_blocks_ne_zero {S : Type} {X I : Type} [Fintype I] {s : Finset S} {L : Layout S X} (Z : I → ℤ)
    (U : I → X → ℚ) (hZ : ∀ i, Z i ≠ 0) (hU0 : ∃ i, U i ≠ 0) (hs : s.Nonempty)
    (hT : IsBlock s L (fun i => (Z i : ℚ) • U i)) : (∑ i, (Z i : ℚ) • U i) ≠ 0 := by
  obtain ⟨i0, hi0⟩ := hU0
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hi0
  obtain ⟨a, ha⟩ := hs
  have hx0 : ((Z i0 : ℚ) • U i0) x ≠ 0 := by
    simpa [hZ i0] using hx
  intro h0
  have h1 := congrFun h0 x
  rw [Finset.sum_apply, Finset.sum_eq_single i0] at h1
  · exact hx0 h1
  · intro j _ hj
    by_contra hne
    exact hj (hT a ha j i0 x x (L.refl a x) hne hx0)
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- **Many-site collapse at one prime.** For blocks `Z_i • U_i` on the sites `s` with `p^{m_i} ∣ Z_i ≠ 0` and every `U_i`
priced at most `B` at the `p`-adic price `P`: the sum is priced at most `B − (min_i m_i) log p + W(s) log n`. -/
theorem manySite_drop (p : ℕ) [Fact p.Prime] {S : Type} {W : Finset S → ℝ}
    (P : Price W (Rat.AbsoluteValue.padic p)) {X I : Type} [Finite X] [Fintype I] [Nonempty I]
    {s : Finset S} {L : Layout S X} (Z : I → ℤ) (U : I → X → ℚ) (hZ : ∀ i, Z i ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (p : ℤ) ^ m i ∣ Z i) (B : ℝ) (hU : ∀ i, P.val L (U i) ≤ (B : WithBot ℝ))
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L (fun i => (Z i : ℚ) • U i)) :
    P.val L (∑ i, (Z i : ℚ) • U i) ≤
      ((B - ((Finset.univ.inf' Finset.univ_nonempty m : ℕ) : ℝ) * Real.log p + W s * Real.log (Fintype.card I) : ℝ) :
        WithBot ℝ) := by
  refine price_blocks_le P hs hL hT _ (fun i => ?_)
  exact smul_int_le p P.toFlexPrice (hZ i) (hm i) (Finset.inf'_le _ (Finset.mem_univ i)) (U i) B (hU i)

/-- **At one site, no loss.** For blocks living at the single site `a`, the sum is priced at most
`B − (min_i m_i) log p`. -/
theorem manySite_drop_singleton (p : ℕ) [Fact p.Prime] {S : Type} {W : Finset S → ℝ}
    (P : Price W (Rat.AbsoluteValue.padic p)) {X I : Type} [Finite X] [Fintype I] [Nonempty I]
    {a : S} {L : Layout S X} (Z : I → ℤ) (U : I → X → ℚ) (hZ : ∀ i, Z i ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (p : ℤ) ^ m i ∣ Z i) (B : ℝ) (hU : ∀ i, P.val L (U i) ≤ (B : WithBot ℝ))
    (hL : L.supp ⊆ ({a} : Finset S)) (hT : IsBlock {a} L (fun i => (Z i : ℚ) • U i)) :
    P.val L (∑ i, (Z i : ℚ) • U i) ≤
      ((B - ((Finset.univ.inf' Finset.univ_nonempty m : ℕ) : ℝ) * Real.log p : ℝ) : WithBot ℝ) := by
  rw [price_blocks_singleton P hL hT]
  exact Finset.sup_le fun i _ =>
    smul_int_le p P.toFlexPrice (hZ i) (hm i) (Finset.inf'_le _ (Finset.mem_univ i)) (U i) B (hU i)

/-- **Many-site LevelZ, the arithmetic side.** Over a finite set `T` of primes, each `p` with its own price `P p`, unit-block
bound `B p` and collapse exponents `m p i`: the total drop `Σ_{p∈T} (B p − price_p of the sum)` is at least
`Σ_{p∈T} (min_i m_{p,i}) log p − |T| · W(s) log n`, for a sum with some nonzero block. -/
theorem levelZ_manySite {S : Type} {W : Finset S → ℝ} (T : Finset Nat.Primes)
    (P : ∀ p : Nat.Primes, Price W (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)) {X I : Type} [Finite X] [Fintype I]
    [Nonempty I] {s : Finset S} {L : Layout S X} (Z : I → ℤ) (U : I → X → ℚ) (hZ : ∀ i, Z i ≠ 0)
    (m : Nat.Primes → I → ℕ) (hm : ∀ p ∈ T, ∀ i, (p.1 : ℤ) ^ m p i ∣ Z i) (B : Nat.Primes → ℝ)
    (hU : ∀ p ∈ T, ∀ i, (P p).val L (U i) ≤ (B p : WithBot ℝ)) (hU0 : ∃ i, U i ≠ 0)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L (fun i => (Z i : ℚ) • U i)) :
    ∑ p ∈ T, (((Finset.univ.inf' Finset.univ_nonempty (m p) : ℕ) : ℝ) * Real.log p.1) -
        T.card * (W s * Real.log (Fintype.card I)) ≤
      ∑ p ∈ T, (B p - (P p).real L (∑ i, (Z i : ℚ) • U i)) := by
  have hsum := sum_blocks_ne_zero Z U hZ hU0 hs hT
  have key : ∀ p ∈ T, ((Finset.univ.inf' Finset.univ_nonempty (m p) : ℕ) : ℝ) * Real.log p.1 -
      W s * Real.log (Fintype.card I) ≤ B p - (P p).real L (∑ i, (Z i : ℚ) • U i) := by
    intro p hp
    have : Fact p.1.Prime := ⟨p.2⟩
    have h := manySite_drop p.1 (P p) Z U hZ (m p) (hm p hp) (B p) (hU p hp) hs hL hT
    have hne : (P p).val L (∑ i, (Z i : ℚ) • U i) ≠ ⊥ := by
      rw [Ne, (P p).val_eq_bot]; exact hsum
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne
    have hreal : (P p).real L (∑ i, (Z i : ℚ) • U i) = r := by
      unfold FlexPrice.real; rw [← hr]; rfl
    rw [← hr, WithBot.coe_le_coe] at h
    rw [hreal]; linarith
  calc ∑ p ∈ T, (((Finset.univ.inf' Finset.univ_nonempty (m p) : ℕ) : ℝ) * Real.log p.1) -
        T.card * (W s * Real.log (Fintype.card I))
      = ∑ p ∈ T, (((Finset.univ.inf' Finset.univ_nonempty (m p) : ℕ) : ℝ) * Real.log p.1 -
        W s * Real.log (Fintype.card I)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum key

end RH.OpenAIERH.Tensor

#print axioms RH.OpenAIERH.Tensor.manySite_drop
#print axioms RH.OpenAIERH.Tensor.manySite_drop_singleton
#print axioms RH.OpenAIERH.Tensor.levelZ_manySite
#print axioms RH.OpenAIERH.Tensor.smul_int_le
#print axioms RH.OpenAIERH.Tensor.sum_blocks_ne_zero
