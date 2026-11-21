
/-! ### The two Brandt coins `χ₋₄`, `χ₋₃` -/

section Brandt

open RH.LevelJoin.Family RH.LevelJoin.HeckeTwo

theorem chi4R_cases (n : ℕ) : chi4R n = 0 ∨ chi4R n = 1 ∨ chi4R n = -1 := by
  unfold chi4R chi4Z; split_ifs <;> norm_num

theorem chi3R_cases (n : ℕ) : chi3R n = 0 ∨ chi3R n = 1 ∨ chi3R n = -1 := by
  unfold chi3R chi3Z; split_ifs <;> norm_num

/-- `χ₋₄` is primitive: its conductor divides `4`, is not `1` (`χ₋₄ ≠ 1`) and not `2` (`χ₋₄(3) = −1`, while a character
through `ZMod 2` is `1` at `3`). -/
theorem χ4D_isPrimitive : χ4D.IsPrimitive := by
  have hd : χ4D.conductor ∣ 4 := χ4D.conductor_dvd_level
  have h1 : χ4D.conductor ≠ 1 := fun h => χ4D_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h)
  have h2 : χ4D.conductor ≠ 2 := by
    intro h
    have hm := χ4D.conductor_mem_conductorSet
    rw [h] at hm
    obtain ⟨hdvd, χ₀, hχ₀⟩ := hm
    have h3 := congrArg (fun φ : DirichletCharacter ℂ 4 => φ ((3 : ℤ) : ZMod 4)) hχ₀
    simp only at h3
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hdvd ⟨-1, 1, by norm_num⟩] at h3
    have e2 : ((3 : ℤ) : ZMod 2) = 1 := by decide
    rw [e2, map_one] at h3
    have h4 := χ4D_apply 3
    have e4 : ((3 : ℤ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
    rw [e4, h4] at h3
    have : chi4R 3 = -1 := by unfold chi4R chi4Z; norm_num
    rw [this] at h3
    norm_num at h3
  have hmem : χ4D.conductor ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

/-- `χ₋₃` is primitive: its conductor divides the prime `3` and is not `1`. -/
theorem χ3D_isPrimitive : χ3D.IsPrimitive := by
  rcases (Nat.dvd_prime Nat.prime_three).1 χ3D.conductor_dvd_level with h | h
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one).2 h) χ3D_ne_one
  · exact h

/-- The coin `χ₋₄` as a primitive character. -/
def coin4 : PChar := ⟨4, χ4D, χ4D_isPrimitive⟩

/-- The coin `χ₋₃` as a primitive character. -/
def coin3 : PChar := ⟨3, χ3D, χ3D_isPrimitive⟩

theorem coin4_sq : coin4.χ ^ 2 = 1 := sq_eq_one_of_values χ4D chi4R χ4D_apply chi4R_cases
theorem coin3_sq : coin3.χ ^ 2 = 1 := sq_eq_one_of_values χ3D chi3R χ3D_apply chi3R_cases

theorem coin4_ne_one : coin4 ≠ PChar.one := fun h => by
  have := congrArg PChar.N h; simp [coin4, PChar.one] at this
theorem coin3_ne_one : coin3 ≠ PChar.one := fun h => by
  have := congrArg PChar.N h; simp [coin3, PChar.one] at this

/-- The two coins' tails in the family door's `gChi`. -/
theorem tailsF_coin4 {x : ℝ} (hx : 0 ≤ x) : tailsF coin4 x = RH.GzDoor.Gz x - (RH.FamilyDoor.gChi χ4D x).re := by
  rw [tailsF, gChiL_eq _ χ4D_ne_one hx]; rfl
theorem tailsF_coin3 {x : ℝ} (hx : 0 ≤ x) : tailsF coin3 x = RH.GzDoor.Gz x - (RH.FamilyDoor.gChi χ3D x).re := by
  rw [tailsF, gChiL_eq _ χ3D_ne_one hx]; rfl

/-- **The Brandt count is the two coins' tails.** `levelFluct = ¼ tails(χ₋₄) + ⅓ tails(χ₋₃)`, where `levelFluct` is the
Riesz-weighted sum over the prime levels `p ≤ x` of `dim − mass` of the Brandt module, plus the proper prime powers, less
its main terms (`RH.LevelJoin.Family.levelFluct_eq`). On the proof path it is how the level count enters each coin's level. -/
theorem levelFluct_eq_tails {x : ℝ} (hx : 0 ≤ x) :
    levelFluct x = (1 / 4) * tailsF coin4 x + (1 / 3) * tailsF coin3 x := by
  have h1 := Gm_eq_level 0 x
  have h2 := Gm_chi2 0 x
  rw [tailsF_coin4 hx, tailsF_coin3 hx]
  push_cast at h1 h2
  linarith

/-- **What nonnegativity gives.** Every term of the level count is `≥ 0` (`dim − mass ∈ {0, ¼, ⅓, 7/12}` at the primes, and
`(1 − χ₋₄)/4 + (1 − χ₋₃)/3 ≥ 0` at every `n`), so the fluctuation is at least minus its main terms: a lower bound of size
`(7/12) x log x`, the side the coins' levels need but not the size `x^{1/2+ε}`. -/
theorem levelFluct_ge_main {x : ℝ} (hx : 0 ≤ x) :
    -((7 / 12) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x)) - (ell χ4D / 4 + ell χ3D / 3) * x
      ≤ levelFluct x := by
  have h : 0 ≤ levelTails x := by
    rw [levelTails_eq_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans (Nat.floor_le hx)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : 0 ≤ x / n - 1 := sub_nonneg.2 ((one_le_div hn0).2 hnx)
    have h2 : 0 ≤ (1 - chi4R n) / 4 + (1 - chi3R n) / 3 := by
      rcases chi4R_cases n with a | a | a <;> rcases chi3R_cases n with b | b | b <;> rw [a, b] <;> norm_num
    have h3 : (0 : ℝ) ≤ (Λ n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    positivity
  unfold levelFluct
  linarith

/-- **Door at `χ₋₄` from the Brandt side.** If for small `ε` the points with `Gz ≤ x^{1/2+ε}` (the trivial level from
above), `levelFluct ≥ −x^{1/2+ε}` (the Brandt level count from below) and `tails(χ₋₃) ≤ x^{1/2+ε}` (the other coin's tails
from above) have windows, the cyclic level of `χ₋₄` has the Stepanov count on windows. On the proof path it fills N4s at
`χ₋₄` from the level count; `tails(χ₋₄) = 4 levelFluct − (4/3) tails(χ₋₃)`. -/
theorem stepanovOnWindows_coin4 (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x |
    RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε) ∧ -x ^ ((1 : ℝ) / 2 + ε) ≤ levelFluct x ∧
      tailsF coin3 x ≤ x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)) : StepanovOnWindows coin4 :=
  stepanovOnWindows_coin coin4 coin4_sq coin4_ne_one fun ε hε hε1 =>
    (h ε hε hε1).mono (x0 := 0) fun x hx ⟨hg, hl, ht⟩ => by
      have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
      have he := levelFluct_eq_tails hx
      exact ⟨by linarith, by linarith⟩

/-- **Door at `χ₋₃` from the Brandt side**, with `tails(χ₋₃) = 3 levelFluct − (3/4) tails(χ₋₄)`. -/
theorem stepanovOnWindows_coin3 (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → HasWindows {x |
    RH.GzDoor.Gz x ≤ x ^ ((1 : ℝ) / 2 + ε) ∧ -x ^ ((1 : ℝ) / 2 + ε) ≤ levelFluct x ∧
      tailsF coin4 x ≤ x ^ ((1 : ℝ) / 2 + ε)} (3 / 2)) : StepanovOnWindows coin3 :=
  stepanovOnWindows_coin coin3 coin3_sq coin3_ne_one fun ε hε hε1 =>
    (h ε hε hε1).mono (x0 := 0) fun x hx ⟨hg, hl, ht⟩ => by
      have hX : 0 ≤ x ^ ((1 : ℝ) / 2 + ε) := Real.rpow_nonneg hx _
      have he := levelFluct_eq_tails hx
      exact ⟨by linarith, by linarith⟩

end Brandt
