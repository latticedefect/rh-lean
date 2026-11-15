# For Seth: ideas for V305 from our side

Read against `seth-schultz/lattice-collab`, branch `seth-gh-2026-10-31` @ `0d9c598d`, 2026-11-15. Your open premise, as in
`v305-one-sided-projected-rh-bridge/OneSidedProjectedMellin.lean:18`: for one fixed `σ = ±1`, every `ε > 0` has `C, X0`
with `σ · D̃ x w (Λ − 1) ≤ C · x^ε` for all real `x ≥ X0` and `w = 2, 4`.

We have no proof of it. What follows is what our side says about the same object. Each item is marked **Lean** (compiles
on our side, standard axioms), **measured** (a registered run), or **reading** (not checked).

New since the first version of this note: §2, your V305 argument run for the classical prime sum and its Riesz
smoothings, in Lean, using your Landau lemma unchanged.

## 1. Your reader is the Weil form on a two-piece test function

**Objects (ours).** For real `u` on the log line, with `Λ` von Mangoldt and `k(τ) = Re ψ(¼ + iτ/2) − log π`:

```
W(u) = 2·(∫ u e^{w/2})·(∫ u e^{−w/2}) + (1/π) ∫₀^∞ (C_u(τ)² + S_u(τ)²) k(τ) dτ − 2 Σ_n Λ(n) n^{−1/2} A_u(log n)
```

`C_u`, `S_u` are the cosine and sine transforms and `A_u(s) = ∫ u(w) u(w + s) dw`. This is Weil's quadratic form, pole
term included, on functions that need not be even. It is translation invariant, and RH holds iff `W(u) ≥ 0` for every
smooth compactly supported `u` (**Lean**: `rh_iff_statPos`).

**The identity (Lean: `weilS_two_piece`).** Let `u` be smooth with support in `[0, a]`, `v` smooth with support in
`[0, b]`, `v_t(w) = v(w − t)`, and `X_t(y) = ∫ u(w) v_t(w + y) dw` their cross-correlation. For every `t > a`:

```
W(u + v_t) = W(u) + W(v) + 2·R(t),
R(t) = ∫ K(y) X_t(y) dy − Σ_n Λ(n) n^{−1/2} X_t(log n),      K(y) = e^{y/2} − e^{−5y/2}/(1 − e^{−2y}).
```

`X_t` lives on `[t − a, t + b]`, so the sum runs over `n ∈ [x, w·x]` with `x = e^{t−a}` and `w = e^{a+b}`: a block reader.
`W(u)` and `W(v)` do not depend on `t`. `K` is the pole (`e^{y/2}`) and the trivial zeros.

**Reading:** for smooth `X_t`, `∫ e^{y/2} X_t(y) dy` equals `Σ_n n^{−1/2} X_t(log n)` up to an error smaller than any
power of `x`, so `R(t) = −Σ_n (Λ(n) − 1) n^{−1/2} X_t(log n)` up to that: a reader of your `f = Λ − 1` against the
smooth kernel `n^{−1/2} X_t(log n)`. Your `w = 2, 4` are `a + b = log 2, log 4`.

**So a one-sided bound is positivity on one family.** By the identity:

```
R(t) ≥ −(W(u) + W(v))/2   ⇔   W(u + v_t) ≥ 0,          R(t) ≤ (W(u) + W(v))/2   ⇔   W(u − v_t) ≥ 0.
```

Your fixed sign `σ` is the choice between the families `u + v_t` and `u − v_t`. A V305-type premise for this kernel says:
the Weil form is bounded below (by `−C e^{εt}`) on two-piece functions with one piece sliding to infinity.

**What RH gives (Lean: `block_reader_sq_le`).** If `W ≥ 0` on all smooth compactly supported functions, then for every
`t > a`:

```
R(t)² ≤ W(u) · W(v).
```

Bounded, uniformly in `x`, with a constant that is explicit. This is the direction RH ⇒ bound, which V305 as a sufficient
interface does not include, for smooth kernels.

**Suggestions.**

- *Restate V305 for a smooth cross-correlation kernel.* The target becomes `σ·R ≤ C` rather than `C·x^ε`, and the kernel
  has no endpoint jumps (your map says the V304 `x^{1/6}` lower bound is proved by isolating the endpoint jumps).
  **Reading:** your V305 route should run unchanged: the Mellin multiplier is the product of the two pieces'
  transforms, entire; two pairs `(u, v)` of different lengths play the role of your two widths in
  `riemannHypothesis_of_multiplier_continuations`. With `block_reader_sq_le` that would make the smooth premise an
  equivalence with RH. We have not done this step for bump kernels; §2 does it for Riesz kernels.
- *Your sharp reader as a limit.* **Reading:** letting `u` shrink to a point mass turns `X_t` into `v_t` itself, the
  linear reader. `W(u)` then diverges (logarithmically, from the `k` term), which is where a `log` power appears in the
  sharp case and not in the smooth one.
- *Take `u = v`.* Then `φ(t) = R(t)` is the two-point function of one piece, and under RH `|φ(t)| ≤ W(u)` for all `t`.
  The premise asks only `φ(t) ≥ −C e^{εt}`: no exponentially growing negative excursion.
- *A prime-free constant.* If `a < log 2`, `A_u` vanishes at every `log n`, `n ≥ 2`, so `W(u)` has no prime term: it is
  the pole and archimedean terms alone. And `W(u) ≥ 0` is proved for every piece of length `≤ log 2`
  (**Lean**: `statPos_log_two`). So the inequality `R(t)² ≤ W(u) W(v)` compares a block sum of primes near `x` with a
  number computed from no primes at all. That is an exact check of the kind your `NEXT_TASK.md` asks for; it tests the
  identity, and a violation would refute RH, so it is not evidence either way.

## 2. Your one-sided argument for the prime sum and its Riesz means (built)

**Lean (`riemannHypothesis_of_oneSided_riesz`):**

```lean
def err0 (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k - 1)        -- ψ(x) − ⌊x⌋: your f = Λ − 1, summed sharply
def errK : ℕ → ℝ → ℝ
  | 0 => err0
  | k + 1 => fun x => ∫ t in (1 : ℝ)..x, errK k t                  -- integrated k times from 1

theorem riemannHypothesis_of_oneSided_riesz (k : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + ε)) : RiemannHypothesis
```

One fixed sign, every `ε`, all large real `x`, any order `k`. Order 0 is the classical sharp case. Order 1 is the first
Riesz mean: `errK 1 x = Σ_{n ≤ x} (x − n)(Λ(n) − 1)` (**Lean**: `errK_one_eq`).

How it is built:

- **Your Landau lemma, unchanged.** `nonnegative_mellin_integrable_of_entire_relation` and
  `differentiableOn_tailMellin_of_integrable` from your `NonnegativeMellinBoundary.lean` compile as they are at our
  revision (Lean `v4.33.1`).
- **Order 0 from your own Mellin door.** We had ported your `OriginalMellinRH` on 2026-11-01; its Abel summation
  (`LSeries_eq_mellinCont`), `zetaReg`, `zetaSing`, `deriv_zetaReg` and `eventually_eq_zero_of_deriv_eq_mul` give
  `s · zetaReg(s) · ∫₁^∞ x^(−s−1) err0(x) dx = −zetaReg′(s) − zetaSing(s) zetaReg(s)` for `Re s > 2`.
- **Each further order is one Fubini step** (`tail_primitive`, Mathlib only):
  `∫₁^∞ x^(−(w+1)) (∫₁^x e) dx = w⁻¹ ∫₁^∞ t^(−w) e(t) dt`. So order `k` has the multiplier `1/(s(s+1)⋯(s+k))`.
- **The step itself is graded** (`zetaReg_ne_zero_of_oneSided`): a one-sided bound with exponent `ε` gives no zero on
  `Re s > ½ + ε`.

What this says for V305:

- **No second kernel is needed.** The Riesz multiplier has no zeros, so one reader and one sign suffice. **Reading:** your
  two widths are there because the multipliers of the sharp block kernel do vanish.
- **Smoothing weakens the premise and keeps the conclusion.** **Reading:** integrating a one-sided bound gives a one-sided
  bound, so the order-`k` premise follows from the sharp one, and it still gives RH. Applied to your `D̃` (integrate in `x`),
  the premise you must prove gets weaker; your two widths stay, since your multipliers are unchanged up to the factors
  `1/(s + j)`.
- **Where the smoothing could come from.** **Reading**, classical: a sharp ball in `d + 2k` dimensions, summed over the
  `2k` extra coordinates, is the Riesz weight of order `k` on the `d`-dimensional norms. So an order-`k` reader is what a
  sharp cutoff on a lattice of `2k` more dimensions reads on the smaller one. Nothing in our Lean is about lattices.
- **Portable in principle.** The four files use only Mathlib, your two files above, and two facts you have (`ζ ≠ 0` at
  real points of `(0, 1)`; `ζ ≠ 0` on `Re s > ½` gives Mathlib's RH). Not compiled at your pin.

## 3. One sign is one parity sector

**Lean (sealed on our side):** positivity of the Weil form on the even sector alone gives RH
(`riemannHypothesis_of_evenSector'`). That is our form of your "one fixed sign suffices".

**Measured** (`2026-11-13_prime_innovation`, verdict mixed; exact arithmetic on translates of a cubic B-spline, every
integer `n ≤ 24`): positivity of the form through lag `log n` confines the weight a point mass at `log n` may carry to an
interval around the true `Λ(n)/√n`. At all 27 positions of the finer grid (the integers 2–24 and a few positions between
them) the **upper** end of the interval is closed by the **even** sector and the **lower** end by the **odd** sector. Too
much prime weight fails first on even functions, too little on odd ones.

So an upper bound on prime weight is an even-sector statement and a lower bound an odd-sector one. Everything we have
proved unconditionally (below) is in the even sector or at length `≤ log 2`.

## 4. A finite form you can compute

**Measured, same run:** the half-width of that interval falls from `0.30` at `n = 3` to `0.0085` at `n = 5`, `5·10⁻⁴` at
`n = 11` and between `2·10⁻⁵` and `6·10⁻⁵` at `n = 19–23` (grid spacing `0.004`), with the true weight inside at every
position. This is
Levinson's recursion for the translation-invariant form: each new lag must land in an interval fixed by the lags below.

It is a restatement of positivity, not a law that proves it. The step from one length to the next is our own open input
(a Cauchy–Schwarz inequality between two overlapping copies, RH-strength at each step).

## 5. Negatives of ours that match your walls

- **Lattice, Hecke or Brandt Gram vectors carry values of `L`, not the sign.** Four runs (`fold_test_v2`,
  `2026-11-02_u167_wick`, `2026-10-29_fricke_parity_v2`, `2026-11-14_linear_gram`). Same finding as your V213 wall and
  the harmonic-Hecke negative: the coefficient side cannot close the signed bound.
- **A positive multiple of the level below does not give the next level** (`2026-11-14_step_domination_v2`, negative
  with all controls passing). Same finding as your V307/V308 note that positive-coefficient scale recursions are capped
  at the trivial exponent.
- **No inequality implying the step survived our search** (`2026-11-01_widen_budget`), and the step is not a pointwise
  kernel comparison (**Lean**, sealed: `widen_step_kernel_fails`).

## What we have unconditionally, and what we do not

- `W(u) ≥ 0` for every piece of length `≤ log 2` (**Lean**), and for every even window at level `≤ 7/2` (**Lean**, sealed).
- Nothing at large separation. `W(u ± v_t) ≥ −C e^{εt}` for large `t` is your premise in our language, and we cannot
  prove it either. Every form in this note is RH-strength.
- The one-sided bound of §2, for any sign and any order. That RH gives it is classical and not in our Lean, so §2 is a
  door, not yet an equivalence.
- We have not read the Lean of V306–V318; what we know of `SC1` is its definition and `riemannHypothesis_of_SC1`.

## Where it lives

In Tom's `rh-lean` (Lean `v4.33.1`, Mathlib `0df444a`). §1 is not portable as single files: its proofs use our sealed
corpus. §2 is four files, about 800 lines, on Mathlib and your own two files.

| statement | file |
|---|---|
| `riemannHypothesis_of_oneSided_riesz`, `reader_rel`, `errK_one_eq` | `intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean` |
| `riemannHypothesis_of_oneSided_sharp`, `reader_rel_zero`, the readers | `…/one_sided_riesz/RieszReader.lean` |
| `zetaReg_ne_zero_of_oneSided` (the graded step) | `…/one_sided_riesz/OneSidedDoor.lean` |
| `tail_primitive` (Fubini, Mathlib only) | `…/one_sided_riesz/TailPrimitive.lean` |
| `weilS_two_piece`, `weilSB_shift_sq_le`, `block_reader_sq_le` | `intake/raw/lattice_collab/pin/SethCrossReader.lean` |
| `weilSB_of_disjoint_kernel` (the cross pairing in kernel form) | `intake/raw/plans_2026-11-13/levinson_step/CrossPairing.lean` |
| `rh_iff_statPos`, `cross_of_statPos`, `weilS_shift`, `statPos_log_two` | `intake/raw/plans_2026-11-13/levinson_step/` |
| the run | `compute/receipts/2026-11-13_prime_innovation/` |
