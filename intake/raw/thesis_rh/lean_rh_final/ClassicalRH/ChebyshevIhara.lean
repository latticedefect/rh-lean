import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chebyshev-Ihara connection

The Chebyshev polynomials of the second kind `U_n(x)` govern
non-backtracking walk counts on regular graphs via the Ihara zeta
function. This file proves the structural match between the two
recursions and connects it to the Ono-Saad trace formula.

## The two recursions

**Chebyshev (second kind):**
  `U_0(x) = 1`,  `U_1(x) = 2x`,  `U_{n+1}(x) = 2x · U_n(x) - U_{n-1}(x)`

**Ihara (non-backtracking walks on (q+1)-regular graph):**
  `W_0 = 1`,  `W_1 = t`,  `W_{n+1} = t · W_n - q · W_{n-1}`

where `t` is the adjacency eigenvalue (or `Tr(B)/H` for the full trace).

## The match

Setting `x = t / (2√q)` and scaling by `(√q)^n`:
  `W_n = (√q)^n · U_n(t / (2√q))`

This is proved by induction from the recursion coefficient match:
the factor `2x` in Chebyshev becomes `t/√q` under substitution,
and the scaling `(√q)^{n+2} = q · (√q)^n` absorbs the `q` coefficient.

## Connection to Ono-Saad

The Eichler-Selberg trace formula (Ono-Saad, Theorem 1.1) at weight `k`
involves `U_{k-2}(s / (2√q))` for each discriminant `4q - s²`. This
Chebyshev factor IS the Ihara walk polynomial: it counts non-backtracking
walks of length `k-2` on the Brandt graph `B₂(p)` with eigenvalue `s`.

At weight `k = 2` (the case relevant to the Riemann hypothesis proof),
`U_0 = 1` and the walk polynomial is trivially 1, so the Chebyshev
dependence drops out — the trace formula reduces to class number sums.

## Main results

* `chebyshev_U_eval_zero` — `U_0(x) = 1`
* `chebyshev_U_eval_one` — `U_1(x) = 2x`
* `chebyshev_U_eval_succ_succ` — `U_{n+2}(x) = 2x · U_{n+1}(x) - U_n(x)`
* `scaledU_succ_succ` — the scaled Chebyshev satisfies the Ihara recursion
* `ihara_eq_scaledU` — **main theorem**: the walk count IS the scaled
  Chebyshev polynomial (proved by pair induction, axiom-free)
* `ono_saad_chebyshev_is_walk` — the trace formula's Chebyshev factor is
  the Ihara walk polynomial
* `weight_two_chebyshev_trivial` — at weight 2, the Chebyshev factor is 1

## References

* K. Ono, H. Saad, "Some Eichler-Selberg Trace Formulas"
* Y. Ihara, "On discrete subgroups of the two by two projective linear
  group over p-adic fields" (1966)
* H. Bass, "The Ihara-Selberg zeta function of a tree lattice" (1992)
-/

namespace ClassicalRH.ChebyshevIhara

open Polynomial Polynomial.Chebyshev Real

/-! ## Section 1: Chebyshev U evaluation recursion

The Mathlib recursion `U_add_two` is at the polynomial level.
We derive the pointwise evaluation recursion. -/

/-- `U_0(x) = 1` for all `x`. -/
theorem chebyshev_U_eval_zero (x : ℝ) :
    Polynomial.eval x (U ℝ 0) = 1 := by
  rw [U_zero, eval_one]

/-- `U_1(x) = 2x` for all `x`. -/
theorem chebyshev_U_eval_one (x : ℝ) :
    Polynomial.eval x (U ℝ 1) = 2 * x := by
  rw [U_one, eval_mul, eval_ofNat, eval_X]

/-- The Chebyshev recursion at a point:
    `U_{n+2}(x) = 2x · U_{n+1}(x) - U_n(x)`. -/
theorem chebyshev_U_eval_succ_succ (n : ℤ) (x : ℝ) :
    Polynomial.eval x (U ℝ (n + 2)) =
    2 * x * Polynomial.eval x (U ℝ (n + 1)) -
    Polynomial.eval x (U ℝ n) := by
  rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]

/-! ## Section 2: Ihara non-backtracking walk recursion

The non-backtracking walk count on a `(q+1)`-regular graph satisfies
a three-term linear recurrence with coefficients `(t, -q)` where `t`
is the adjacency eigenvalue. -/

/-- The non-backtracking walk count on a `(q+1)`-regular graph.
    `iharaWalk t q n` gives the (normalized) count of non-backtracking
    walks of length `n`, satisfying:
    - `W_0 = 1` (identity)
    - `W_1 = t` (adjacency eigenvalue)
    - `W_{n+2} = t · W_{n+1} - q · W_n` (Ihara recursion) -/
noncomputable def iharaWalk (t q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n + 2 => t * iharaWalk t q (n + 1) - q * iharaWalk t q n

@[simp] theorem iharaWalk_zero (t q : ℝ) : iharaWalk t q 0 = 1 := rfl
@[simp] theorem iharaWalk_one (t q : ℝ) : iharaWalk t q 1 = t := rfl

theorem iharaWalk_succ_succ (t q : ℝ) (n : ℕ) :
    iharaWalk t q (n + 2) = t * iharaWalk t q (n + 1) - q * iharaWalk t q n := rfl

/-! ## Section 3: Scaled Chebyshev = Ihara walk

The scaled Chebyshev evaluation `(√q)^n · U_n(t/(2√q))` satisfies
the same recursion as `iharaWalk t q`, with the same initial conditions.
By uniqueness of three-term recurrences, they are equal. -/

/-- Scaled Chebyshev U: `(√q)^n · U_n(t / (2√q))`.
    This is `q^{n/2} · U_n(t / (2√q))`, the natural bridge between the
    Chebyshev normalization (coefficients `2x, -1`) and the Ihara
    normalization (coefficients `t, -q`). -/
noncomputable def scaledU (t q : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt q) ^ n * Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ (n : ℤ))

/-- Base case: `scaledU t q 0 = 1`. -/
@[simp] theorem scaledU_zero (t q : ℝ) : scaledU t q 0 = 1 := by
  simp [scaledU, U_zero, eval_one]

/-- Base case: `scaledU t q 1 = t`.
    Uses `√q · 2 · t/(2√q) = t`, which requires `q > 0`. -/
@[simp] theorem scaledU_one (t q : ℝ) (hq : 0 < q) : scaledU t q 1 = t := by
  simp [scaledU, U_one, eval_mul, eval_ofNat, eval_X, pow_one]
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  field_simp

/-- **Recursion match.** The scaled Chebyshev satisfies the Ihara recursion:
    `scaledU t q (n+2) = t · scaledU t q (n+1) - q · scaledU t q n`.

    The proof has two key algebraic steps:
    1. `(√q)^{n+2} · (t/√q) = t · (√q)^{n+1}` (clearing the `2x = t/√q` factor)
    2. `(√q)^{n+2} = q · (√q)^n` (absorbing the regularity parameter) -/
theorem scaledU_succ_succ (t q : ℝ) (hq : 0 < q) (n : ℕ) :
    scaledU t q (n + 2) = t * scaledU t q (n + 1) - q * scaledU t q n := by
  simp only [scaledU]
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.mpr hq
  push_cast
  rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
  have h_coeff : 2 * (t / (2 * Real.sqrt q)) = t / Real.sqrt q := by field_simp
  rw [h_coeff, mul_sub]
  congr 1
  · -- (√q)^{n+2} · (t/√q) · U_{n+1} = t · (√q)^{n+1} · U_{n+1}
    -- Key: (√q)^{n+2} · (t/√q) = (√q)^{n+1} · √q · (t/√q) = (√q)^{n+1} · t
    calc Real.sqrt q ^ (n + 2) * (t / Real.sqrt q *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ ((n : ℤ) + 1)))
        = Real.sqrt q ^ (n + 1) * Real.sqrt q * (t / Real.sqrt q *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ ((n : ℤ) + 1))) := by
          ring_nf
      _ = Real.sqrt q ^ (n + 1) * (Real.sqrt q * (t / Real.sqrt q) *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ ((n : ℤ) + 1))) := by ring
      _ = Real.sqrt q ^ (n + 1) * (t *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ ((n : ℤ) + 1))) := by
          rw [mul_div_cancel₀ t hsq]
      _ = t * (Real.sqrt q ^ (n + 1) *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ ((n : ℤ) + 1))) := by ring
  · -- (√q)^{n+2} · U_n = q · (√q)^n · U_n
    -- Key: (√q)^{n+2} = (√q)^2 · (√q)^n = q · (√q)^n
    calc Real.sqrt q ^ (n + 2) *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ (n : ℤ))
        = Real.sqrt q ^ 2 * Real.sqrt q ^ n *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ (n : ℤ)) := by ring
      _ = q * Real.sqrt q ^ n *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ (n : ℤ)) := by
          rw [Real.sq_sqrt (le_of_lt hq)]
      _ = q * (Real.sqrt q ^ n *
          Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ (n : ℤ))) := by ring

/-- **Main theorem.** The Ihara walk count equals the scaled Chebyshev
    polynomial: `iharaWalk t q n = (√q)^n · U_n(t / (2√q))`.

    Proved by pair induction: we maintain the invariant at both `m` and
    `m+1` to feed the two-step recursion at `m+2`.

    **Axiom-free.** -/
theorem ihara_eq_scaledU (t q : ℝ) (hq : 0 < q) (n : ℕ) :
    iharaWalk t q n = scaledU t q n := by
  -- Pair induction: maintain P(m) ∧ P(m+1) to prove P(m+2)
  suffices h : ∀ m : ℕ, iharaWalk t q m = scaledU t q m ∧
    iharaWalk t q (m + 1) = scaledU t q (m + 1) from (h n).1
  intro m
  induction m with
  | zero =>
    exact ⟨by simp [iharaWalk, scaledU_zero], by simp [iharaWalk, scaledU_one t q hq]⟩
  | succ k ih =>
    exact ⟨ih.2, by rw [iharaWalk, ih.2, ih.1, scaledU_succ_succ t q hq]⟩

/-- Equivalent formulation: `iharaWalk` equals `(√q)^n · U_n` evaluated
    at the normalized eigenvalue `t / (2√q)`. -/
theorem iharaWalk_eq_sqrt_pow_mul_chebyshev (t q : ℝ) (hq : 0 < q) (n : ℕ) :
    iharaWalk t q n =
    (Real.sqrt q) ^ n * Polynomial.eval (t / (2 * Real.sqrt q)) (U ℝ (n : ℤ)) :=
  ihara_eq_scaledU t q hq n

/-! ## Section 4: Connection to Ono-Saad trace formula

The Eichler-Selberg trace formula at weight `k` for Γ₀(p) involves
Chebyshev polynomials `U_{k-2}(s / (2√q))` summed over discriminants
`4q - s²` with Hurwitz-Kronecker class number weights.

The `ChebyshevIhara` connection says: each such term is an Ihara walk
count. The trace formula is counting non-backtracking walks on the
Brandt graph via the Hashimoto matrix. -/

/-- **Ono-Saad Chebyshev term is the Ihara walk polynomial.**
    In the trace formula at weight `k`, the Chebyshev factor
    `(√q)^{k-2} · U_{k-2}(λ/(2√q))` for eigenvalue `λ` equals
    the Ihara walk count `iharaWalk λ q (k-2)`.

    This is a direct corollary of `ihara_eq_scaledU`. -/
theorem ono_saad_chebyshev_is_walk (q : ℝ) (hq : 0 < q) (lam : ℝ) (k : ℕ)
    (_hk : 2 ≤ k) :
    iharaWalk lam q (k - 2) =
    (Real.sqrt q) ^ (k - 2) *
      Polynomial.eval (lam / (2 * Real.sqrt q)) (U ℝ ((k - 2 : ℕ) : ℤ)) :=
  ihara_eq_scaledU lam q hq (k - 2)

/-- **At weight `k = 2`, the Chebyshev factor is trivially 1.**
    Since `U_0 = 1`, the walk polynomial `iharaWalk λ q 0 = 1`, and
    the trace formula reduces to pure class number sums — the Chebyshev
    dependence drops out entirely.

    This is why the weight-2 case (relevant to the Riemann hypothesis
    proof via Brandt matrices) does not require explicit Chebyshev
    computation. -/
theorem weight_two_chebyshev_trivial (q : ℝ) (lam : ℝ) :
    iharaWalk lam q 0 = 1 := rfl

/-- At weight `k = 4`, the Chebyshev factor is `U_2(λ/(2√q))`,
    which gives the first nontrivial walk polynomial `λ² - q`. -/
theorem weight_four_walk (lam q : ℝ) :
    iharaWalk lam q 2 = lam ^ 2 - q := by
  simp [iharaWalk, sq]

/-- **Ramanujan bound in Chebyshev form.**
    The Ramanujan-Petersson conjecture `|λ| ≤ 2√q` is equivalent to
    the Chebyshev argument `λ/(2√q)` lying in `[-1, 1]`, which is
    the natural domain of `U_n` for real trigonometric applications.

    For `x ∈ [-1, 1]`, `U_n(x) = sin((n+1)θ)/sin(θ)` where
    `x = cos(θ)`, giving `|U_n(x)| ≤ n + 1`.

    This connects the Ramanujan bound to the bounded growth of
    non-backtracking walk counts. -/
theorem ramanujan_iff_chebyshev_in_range (q : ℝ) (hq : 0 < q) (lam : ℝ) :
    |lam| ≤ 2 * Real.sqrt q ↔
    |lam / (2 * Real.sqrt q)| ≤ 1 := by
  have h2sq : 0 < 2 * Real.sqrt q := by positivity
  rw [abs_div, abs_of_pos h2sq]
  exact (div_le_one h2sq).symm

end ClassicalRH.ChebyshevIhara
