import ClassicalRH.Confluence.CombBridge

/-!
# `DirichletCancel` — the cancellation brick: Λ is DETERMINED by σ₁

The ledger's named next brick (2026-07-10, "ClassNumberComb SEALED"):
`CombBridge.vonMangoldt_mul_sigma_one` proves the identity
`Λ ∗ σ₁ = log ∗ id`, and `CombEval` evaluates it at `n ≤ 5` off the
class-number coordinates of `ClassNumberComb`. Both read the identity in
one direction only. This module supplies the converse — the Dirichlet
cancellation that turns the bridge into a *characterisation*:

  **`f ∗ σ₁ = log ∗ id  →  f = Λ`**

The mechanism is the unit at the bottom of the Dirichlet ring: `σ₁(1) = 1`,
so the `(n, 1)` term of `(f ∗ σ₁)(n)` is `f n` itself and every other term
of the convolution sits at a strictly smaller argument. Mathlib carries the
invertibility of `ζ` alone (`ArithmeticFunction.zetaUnit`, inverse `μ`,
`NumberTheory/ArithmeticFunction/Moebius.lean`), which does not transfer to
`σ₁ = ζ ∗ id` without an inverse for `id`; so the cancellation is taken
directly from the convolution's own shape
(`ArithmeticFunction.mul_apply` over `Nat.divisorsAntidiagonal`).

Background lane: no root-socket claim.
-/

namespace ClassicalRH.Confluence.DirichletCancel

open ArithmeticFunction

/-- **The non-zero-divisor lemma of the Dirichlet ring.** If `h 1` is a unit
of `R` then `h` kills nothing: `k ∗ h = 0` forces `k = 0`. Strong induction on
`n` — in `(k ∗ h)(n) = Σ_{ij = n} k(i)h(j)` every summand other than `(n, 1)`
has `i < n`, so the identity reads `k(n) · h(1) = 0`. -/
theorem eq_zero_of_mul_eq_zero_of_isUnit_apply_one {R : Type*} [CommRing R]
    {h k : ArithmeticFunction R} (h1 : IsUnit (h 1)) (H : k * h = 0) : k = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hmem : ((n, 1) : ℕ × ℕ) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn0⟩
    have hsum : ((k * h) n) = k n * h 1 := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_single_of_mem _ hmem ?_
      rintro ⟨i, j⟩ hb hbne
      obtain ⟨hij, -⟩ := Nat.mem_divisorsAntidiagonal.mp hb
      have hile : i ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨j, hij.symm⟩
      have hine : i ≠ n := by
        rintro rfl
        have hj : j = 1 :=
          Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) (by simpa using hij)
        exact hbne (by simp [hj])
      simp [ih i (lt_of_le_of_ne hile hine)]
    have : k n * h 1 = 0 := by rw [← hsum, H]; simp
    simpa using h1.mul_left_cancel (b := k n) (c := 0) (by simpa [mul_comm] using this)

/-- **THE DIRICHLET CANCELLATION**: `σ₁` cancels from Dirichlet products.
Valid because `σ₁(1) = 1` is a unit of the coefficient ring, which makes
`σ₁` a non-zero-divisor in the Dirichlet ring — the crystal's row-sum
function loses no information under convolution. -/
theorem sigma_one_cancel (f g : ArithmeticFunction ℝ)
    (H : f * ↑(ArithmeticFunction.sigma 1) = g * ↑(ArithmeticFunction.sigma 1)) :
    f = g := by
  have hs : (ArithmeticFunction.sigma 1) 1 = 1 := by simp
  have h1 : IsUnit ((↑(ArithmeticFunction.sigma 1) : ArithmeticFunction ℝ) 1) := by
    rw [ArithmeticFunction.natCoe_apply, hs, Nat.cast_one]
    exact isUnit_one
  have hzero : (f - g) * ↑(ArithmeticFunction.sigma 1) = 0 := by
    rw [sub_mul, H, sub_self]
  have := eq_zero_of_mul_eq_zero_of_isUnit_apply_one h1 hzero
  exact sub_eq_zero.mp this

/-- **Λ CHARACTERISED BY THE CRYSTAL'S ROW SUMS.** Composing the cancellation
with `CombBridge.vonMangoldt_mul_sigma_one` (`Λ ∗ σ₁ = log ∗ id`): the von
Mangoldt function is *the* arithmetic function whose `σ₁`-convolution is
`log ∗ id`. The comb's weights are not merely consistent with the photon
line — they are determined by it. -/
theorem vonMangoldt_unique (f : ArithmeticFunction ℝ)
    (H : f * ↑(ArithmeticFunction.sigma 1) =
      (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1)) :
    f = (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) :=
  sigma_one_cancel f _ (H.trans CombBridge.vonMangoldt_mul_sigma_one.symm)

/-- The characterisation in biconditional form: `CombBridge`'s identity is
not merely necessary for `f = Λ`, it is sufficient. (The forward direction
is the bridge itself, so the statement is not vacuous.) -/
theorem vonMangoldt_mul_sigma_one_iff (f : ArithmeticFunction ℝ) :
    f * ↑(ArithmeticFunction.sigma 1) =
        (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1) ↔
      f = (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) :=
  ⟨vonMangoldt_unique f, fun h => h ▸ CombBridge.vonMangoldt_mul_sigma_one⟩

/-- **Λ IS THE UNIQUE SOLUTION.** Existence (`CombBridge`) plus the
cancellation: exactly one arithmetic function convolves with the crystal's
row-sum function to give `log ∗ id`, and it is the prime comb's weight. -/
theorem existsUnique_mul_sigma_one_eq :
    ∃! f : ArithmeticFunction ℝ,
      f * ↑(ArithmeticFunction.sigma 1) =
        (ArithmeticFunction.log : ArithmeticFunction ℝ) * ↑(ArithmeticFunction.pow 1) :=
  ⟨(ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ),
    CombBridge.vonMangoldt_mul_sigma_one, fun f hf => vonMangoldt_unique f hf⟩

end ClassicalRH.Confluence.DirichletCancel
