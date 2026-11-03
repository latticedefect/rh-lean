# NOTES: door `widen_core` (2026-11-03)

Lean: `DoorWiden.lean` (intake, lean-lsp only, no `sorry`, standard axioms on every theorem checked with `lean_verify`).
Attempts: `ATTEMPTS.md`. **The door is not closed and not reduced.** Nothing hypothesis-free of type `RiemannHypothesis`.

## 1. What is proved (all `propext, Classical.choice, Quot.sound`)
* `weilForm_eq_of_level`, `pfLevel_iff_all_cuts`: `W_x(g) = W_y(g)` for `g` of level `y`, every `x >= y`. The widening step compares
  one fixed form on a growing family of supports; there is no "exact identity for `W_{n+1} - W_n`" (it is 0 on the larger windows).
* `pfL_between`, `pfL_mono`, `weilFormL_*`: with the prime weight `lam`, the set of weights with photon-free positivity at a level is an
  interval, nested in the level. Combined with the registered data (`prime_weight`: at x = 2.99 only `lam in (0.99856, 1 + 1.3e-6)`;
  `edge_scan`: width ~1e-10 from x = 4.5; `widen_budget`: the `lam = 1.01` control has `lambda(3) < 0`): every property of the form that
  is invariant under `lam` near 1 (Z-structure, positive simple ground state, one negative square, Gram/Schur/Sylvester forms) is shared
  by controls that fail, so none can imply the step.
* `groundState_repr`, `groundState_ge`: the Doob representation of a finite Z-form; "`mu_1 >= 0`" is the Poincare inequality of the
  ground-state chain with constant `|lambda_0|`; the slack is `mu_1 ~ e^{-12.9 x}`, so no curvature / Cheeger bound can reach it.
* `rh_of_margin_induction`: induction with a quantitative margin hypothesis (not a reduction, see docstring).
* `isWindow_Hop`, `poleMoment_Hop`, `weilForm_Hop_nonneg_of_pfLevel`: `H = 1/4 - d^2/dw^2` removes the photon. Converse unfinished.
* `widen_core_of_brandt_banach`, `rh_of_brandt_banach`, `brandt_banach_hyps_of_widen_core`, `banach_hyps_of_widen_core`: the Banach
  route with Brandt/Hecke cascade levels: positivity of the approximants is free (Hodge + photon compatibility); with `U` unconstrained
  the hypotheses are equivalent to `widen_core`.

## 2. Best reduction reached
None below the leaf. The tightest honest statement: the step needs
(a) maps `U n k : windows -> (L k).V` (Brandt/Hecke levels `L k`), with `B_k(U g, H) = 0` for pole-free `g`, and
(b) `|-B_{k+1}(U_{k+1} g) - W_n g| <= kappa |-B_k(U_k g) - W_n g|`, `kappa < 1`;
and (a)-(b) with `U` arbitrary are equivalent to `widen_core` (`brandt_banach_hyps_of_widen_core`). The modular polynomials supply the
`T_p` on `L k`; they enter only through constraints on `U` (linear, `U(heckeW p g) = T_p U g`). That intertwining is impossible exactly
(Satake angles of a generic eigenform are not multiples of one `tau log p`; registered `hecke_generator` NEG), and the level forms that
Deligne makes positive are single-prime pencils, not the joint form with the archimedean term. The remaining unlogged degree of freedom is
an approximate intertwiner with a controlled error; no theorem relates that error to the sign of `W_n`.

## 3. Readings (hypotheses, not results)
**R1. Near-null vectors are Polya-kernel tails.** If `Phi` is the Riemann/Polya kernel (`FT Phi = Xi`), `Phi 1_{|w|<=L}` has
`hat g(gamma) = -hat tail(gamma) ~ Phi(L) ~ e^{-pi x}` at every zero, so by the explicit formula (pole included) it is a trial vector of size
`e^{-2 pi x} poly` for the FULL form's ground state (the photon paid by the pole; `ground_state`). Photon-free analogues need
`hat g(+-i/2) = 0` too: `g = H Phi` truncated (symbol `(tau^2 + 1/4) Xi`), the same `H` as in `poleMoment_Hop`. Data: `even_0(W)` decays at
~11.2-11.7 per unit x, `A_0 mu_1` at ~10.5 (parity_gap, unconverged for x >= 6); `4 pi = 12.57`. This ties the near-null space (what a step must
propagate: `A(e, phi_1) = 0` to relative `e^{-12.9 x}` for every new shell function `e`) to the existing Polya / Hadamard / de Bruijn
material. Untested; the rates are 4-point fits.
**R2. Krein / Levinson recursion.** The full Weil form is Toeplitz (translation-invariant kernel `2cosh(t/2) + K_arch(t) - comb`) on
even windows; `PFLevel x` iff that kernel restricted to lags `|t| < log x` has a positive-definite extension. The step adds lags
`(log n, log(n+1))` on which the data is the pure archimedean kernel (no primes) and the prime kick sits at the endpoint, where it costs
nothing (`weilForm_succ_eq`). The Schur parameter then flows (free stretch) and jumps (prime power); positivity is `|a| < 1` throughout.
Same strength as the leaf; not in the repo (no Levinson / accelerant / Schur parameter anywhere); needs Krein's continual theory.
**R3. Grönwall.** A differential inequality `d ln mu_1/dx >= -C` would give `mu_1(x) >= mu_1(2) e^{-C(x-2)} > 0` for all x. Data: the
log-slope of A_0's second eigenvalue is bounded (-4.8 at x ~ 2.2 to -10.5 at x ~ 5.5, saturating). Needs `b_1^2 <= C mu_1 S`
(exterior residual of the near-null vector against the shell Schur complement `S`); `S` is the level-(n+1) quantity itself unless R1 makes
the near-null vectors explicit.

## 4. Single most promising next attempt
Make R1 precise and use it for R3: with `H`-conjugated windows (`f -> W(H f)`, finish the Green's function in `DoorWiden.lean` Part E so the
photon constraint disappears), write the first near-null vector as `H(Phi 1_{|w|<=L})`, compute its exterior residual `b_1` in closed form
(it is a Polya tail), and test `d ln mu_1/dx >= -C` against that closed form for the first free stretch `n_0 = 5, n_1 = 7` before
attempting any proof. If the closed form already shows `b_1^2 / (mu_1 S)` unbounded, the Grönwall shape is dead and so is anything that treats
`mu_1` as a single decaying quantity (the near-null space is then genuinely multi-dimensional and R2's recursion is the only exact shape left).

## 5. Not done / caveats
* No new numerics were run (no write access outside this folder; `parity_gap.py` needs a cache file). All data cited is from existing receipts.
* Part E's converse (surjectivity of `H` onto pole-free windows) is unfinished.
* Nothing was re-run from the NEG list in READING_NOTES.
