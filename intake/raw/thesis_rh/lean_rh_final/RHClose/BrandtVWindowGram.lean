import RHClose.BrandtPlancherelWindow

/-!
# BrandtVWindowGram -- a window on the Plancherel basis has a diagonal mass Gram

`BrandtPlancherelWindow` proves the pairwise orthogonality of the Plancherel elements
`V_a = T_{q^a} − T_{q^{a−2}}` for the Brandt mass form: `massInnerV q q a b = 0` whenever
`a ≠ b`, and `massInnerV q q a a = q^{a−1} + q^a`.

This file draws the immediate consequence for a window written on that basis.  For any
finitely supported real coefficient `β` on exponents `≥ 2`, the mass quadratic form

`∑_{a ∈ s} ∑_{b ∈ s} β a · β b · massInnerV q q a b`

collapses to the diagonal `∑_{a ∈ s} β a ^ 2 · (q^{a−1} + q^a)`.  There is no cross term at
any pair of teeth: the registered cross excess `X_f` of `PROOF-PATH` is gone as a matter of
linear algebra, with every prime power still carried.

The form is also nonnegative, and vanishes only if every coefficient does — so the `V`-window
has no null directions in the mass form, unlike the raw tooth basis.

NOT proved here: anything about the class-number remainder (the horizon question), or that a
`V`-window reproduces the Pólya packing on its diagonal.
-/

namespace RHClose.BrandtVWindowGram

open scoped BigOperators
open RHClose.BrandtMassInner
open RHClose.BrandtPlancherelWindow

noncomputable section

/-- The mass quadratic form of a window written on the Plancherel basis. -/
def vWindowMassForm (q : ℕ) (β : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ s, β a * β b * ((massInnerV q q a b : ℤ) : ℝ)

/-- **Diagonal Gram.**  On a support of exponents `≥ 2` the mass form of a `V`-window is its
diagonal: every cross term vanishes by `massInnerV_eq_zero_of_ne`. -/
theorem vWindowMassForm_eq_diagonal {q : ℕ} (hq : q.Prime) (β : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 2 ≤ a) :
    vWindowMassForm q β s =
      ∑ a ∈ s, β a ^ 2 * ((q : ℝ) ^ (a - 1) + (q : ℝ) ^ a) := by
  classical
  unfold vWindowMassForm
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a]
  · have hself : ((massInnerV q q a a : ℤ) : ℝ) = (q : ℝ) ^ (a - 1) + (q : ℝ) ^ a := by
      rw [massInnerV_self hq (hs a ha)]
      push_cast
      ring
    rw [hself]
    ring
  · intro b hb hba
    have hzero : massInnerV q q a b = 0 :=
      massInnerV_eq_zero_of_ne hq (hs a ha) (hs b hb) (Ne.symm hba)
    rw [hzero]
    simp
  · intro hnot
    exact absurd ha hnot

/-- The mass form of a `V`-window is nonnegative. -/
theorem vWindowMassForm_nonneg {q : ℕ} (hq : q.Prime) (β : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 2 ≤ a) : 0 ≤ vWindowMassForm q β s := by
  rw [vWindowMassForm_eq_diagonal hq β s hs]
  refine Finset.sum_nonneg fun a ha => ?_
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  positivity

/-- **No null directions.**  The mass form of a `V`-window vanishes only when every coefficient
on the support does; the Plancherel norms `q^{a−1} + q^a` are strictly positive. -/
theorem eq_zero_of_vWindowMassForm_eq_zero {q : ℕ} (hq : q.Prime) (β : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 2 ≤ a) (hzero : vWindowMassForm q β s = 0) :
    ∀ a ∈ s, β a = 0 := by
  classical
  rw [vWindowMassForm_eq_diagonal hq β s hs] at hzero
  have hnn : ∀ a ∈ s, 0 ≤ β a ^ 2 * ((q : ℝ) ^ (a - 1) + (q : ℝ) ^ a) := by
    intro a _
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    positivity
  intro a ha
  have hterm : β a ^ 2 * ((q : ℝ) ^ (a - 1) + (q : ℝ) ^ a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero a ha
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hq.pos
  have hnorm : (0 : ℝ) < (q : ℝ) ^ (a - 1) + (q : ℝ) ^ a := by positivity
  have hsq : β a ^ 2 = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact h
    · exact absurd h hnorm.ne'
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq

#print axioms vWindowMassForm_eq_diagonal
#print axioms vWindowMassForm_nonneg
#print axioms eq_zero_of_vWindowMassForm_eq_zero

end

end RHClose.BrandtVWindowGram
