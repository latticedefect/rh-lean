# twin_gold_fqt — Lichtman's short proof of twin primes and Goldbach over F_q[T], against the record (2026-12-13)

Tom sent the link `https://github.com/primitiveprime/TwinGoldFqt/blob/main/TwinGoldFqt.pdf`.

**Source.**
- Repository: `primitiveprime/TwinGoldFqt` @ `67d6ad6bf08ec995e388916cc9f79ba55e717019`, committed 2026-12-12.
- Contents: `README.md` and `TwinGoldFqt.pdf`. The PDF is 6 pages, sha256 `8e99933b…5ffee96c`.
- All 6 pages and the README were read end to end. The PDF is not copied here; its licence is not stated.
- As printed: J. D. Lichtman, "A short proof of the twin prime and Goldbach conjectures over F_q[T]". It says it "was
  developed over several discussions with GPT 6.0-6.2 Astra".
- **Not read:** the papers it cites. In particular [5], "A short proof of Deligne's bound for Frobenius eigenvalues, after
  Alpöge", Hexagon (2026), is not in the record.

## What it proves

**Theorem 1.** For `q` a power of an odd prime `p` with `q > (600ep)²` there is `c = c_q > 0` such that, uniformly for
`0 ≠ h`, `deg h < n`:

`Σ_{F ∈ M_n} Λ(F) Λ(F + h) = 𝔖_q(h) q^n + O_q(q^{(1−c)n})`,

where `𝔖_q(h) = Π_{P|h} (1 − |P|⁻¹)⁻¹ · Π_{P∤h} (1 − (|P| − 1)⁻²)`.

So `#{F monic of degree n : F, F + h irreducible} ~ 𝔖_q(h) qⁿ/n²`. Goldbach over F_q[T] follows the same way (their
reference [1], Remark 1.2). The result was first proved by Sawin–Shusterman (Ann. of Math. 2022). The error was later improved
to `q^{23n/24}` by Gou–Wang–Xu.

## The method, as written

1. **Short and long divisors.** Write `Λ(F) = −Σ_{C|F} μ(C) deg C`. The divisors are split at `J = ⌊101n/200⌋`.
2. **Short divisors (Proposition 1).** For squarefree `g` of degree `m ≤ J` and a unit `a` mod `g`:
   `Σ_{F≡a mod g} Λ(F) = qⁿ/φ(g) + O_q(q^{(1−δ)(n−m)})`, with `δ = ½ log_q(√q/(600ep))`.
   - This holds for each modulus of degree up to `101n/200`, past `n/2`. A square-root bound for each character alone would be
     useless there.
   - The proof never uses characters. It compares two residue classes `a`, `b` through the family `a(t) = (1 − t)a + tb`,
     with the ordered-root cover and the twisted trace formula.
   - Deligne's weights bound `S_a(s) − S_b(s)` by `C q^{s(D+1)/2}` for every `s`. The constant `C` is not explicit.
   - **The pole argument** (from the Claude–Alpöge proof of Deligne's bound) turns that into an explicit bound at `s = 1`:
     - grouping equal eigenvalues, `S_a(s) − S_b(s) = Σ c_α α^s`;
     - the generating series is holomorphic for `|z| < q^{−(D+1)/2}`;
     - its rational form has a pole at `1/α` whenever `c_α ≠ 0`, so `|α| ≤ q^{(D+1)/2}`;
     - the total multiplicity `Σ|c_α|` is bounded by Betti numbers of the unit group `G_a`: `b_c(G_a) ≤ 2^{D+5n+1}`
       (Lemma 2, Betti bound for intersections of quadrics). Since `q > (600ep)²`, `√q` beats `2⁵ⁿ`.
   - Averaging over `b` gives the main term.
3. **Long divisors (Proposition 2).** Möbius sums `μ(C)`, `μ(C)μ(Z)` along arithmetic progressions:
   - Pellet's formula `μ(f) = (−1)^m η_q(disc f)` turns them into quadratic-character sums;
   - the derivative is fixed;
   - a short-versus-complete trace-sum comparison (Lemma 3, Sawin–Shusterman's conductor bound, Kummer local systems) bounds
     them.
4. **The main term.** `A_h(z) = Σ μ(C)/φ(C) z^{deg C} = (1 − z) H_h(z)`, so the sum of the short-divisor main terms is
   `−A_h′(1) = 𝔖_q(h)`. Cauchy's bound on `|z| ≤ √q` controls the tail.

## Against the record and the joins of 2026-12-12

**1. Proposition 1 is the function-field form of the object the joins isolate.**
- Primes in one residue class mod `g` are primes with one Frobenius in the Carlitz cyclotomic extension for `g`.
- That is the Frobenius-class count of `openai_erh/CountJoin.lean` and `LevelJoin.lean`, on `ℚ(ζ_N)` there.
- Alpöge's `WindowBound` (`Gm ≤ x^θ` on windows at `Level.cyc ψ`) is the number-field bound on it. `GmJoin.gm_cyc_eq` writes
  it in OpenAI's count.
- Over F_q[T] the bound is proved, with level of distribution `101/200` for each modulus, by comparing classes
  geometrically and not through characters.

**2. The pole argument is the mechanism of our windowed Landau step, used the other way.**
- The record's `formB_strip_cyc` and `zeroFreeAll_of_windows` (Alpöge's skeleton) and the `GzDoor` say: a one-sided bound on
  the count on windows gives no zeros above `θ`.
- Lichtman's step says: a bound for every `s` gives no eigenvalue above `q^{(D+1)/2}`, and the bound becomes explicit at
  `s = 1`.
- The quick test below states the abstract form, Mathlib only.

**3. Function fields and shtukas.**
- The record's function-field side has RH for curves (Weil; Stepanov for hyperelliptic curves,
  `Vendor/Nov01/RiemannHypothesisHEC.lean`) and the FLT tree's Frobenius = Hecke (`openai_erh/NOTES.md`, "Shtukas and function
  fields").
- This paper needs Deligne's Weil II (`|α| ≤ q^{w/2}` on `H^i_c`) for higher-dimensional varieties. That is not in the record.
- `hecke_touch` (2026-11-22) has a quick test of twin primes over `F_q[t]` as Frobenius cycles up the tower (Python, no
  Lean).

**4. Twin primes and Goldbach in the record.** `hecke_touch/NOTES.md`, "Odd Goldbach and the RH proof": ternary Goldbach from
Platt's GRH (`RH.GoldbachInput`, quick tests) and even Goldbach only by computation. Nothing over F_q[T] beyond the Python
quick test.

## Quick test (Lean)

`PoleArgument.lean` (namespace `RH.TwinGoldFqt`), Mathlib only:
- `pole_argument`: if `‖Σ_i c_i α_i^s‖ ≤ C R^s` for every `s ≥ 1`, with the `α_i` distinct and `R ≥ 0`, then every `α_i`
  with `c_i ≠ 0` has `‖α_i‖ ≤ R`.
- `pole_argument_bound`: then `‖Σ c_i α_i^s‖ ≤ (Σ‖c_i‖) R^s`, with the explicit constant.

**Status: proved.** All three theorems are on `[propext, Classical.choice, Quot.sound]` (`PoleArgument.out`, `build.sh`).

**The route is an annihilating polynomial, not poles.**
- `annihilate`: with `Q = Π_{i≠j}(X − α_i)`, `Σ_k Q_k S(s + k) = c_j α_j^s Q(α_j)`, and `Q(α_j) ≠ 0` by injectivity.
- So `A‖α_j‖^s ≤ D R^s` for every `s ≥ 1`. This forces `‖α_j‖ ≤ R` (`exists_pow_lt_of_lt_one`).
- It is the finite, algebraic form of "a pole at `1/α` would sit inside the disc of holomorphy".

**What it is.** The abstract core of Lichtman's §2 step, and of the Claude–Alpöge argument it cites: a bound with an unknown
constant for every `s` becomes the explicit `(Σ‖c_i‖) R^s`. It is not joined to the record's windowed Landau step; that
step is analytic (Dirichlet series in `s`), and this one is about finite exponential sums.

## The join with windowed Landau (`UnifiedPole.lean`; Tom: "join the pole argument to our windowed Landau")

No `sorry`; all 6 theorems are on `[propext, Classical.choice, Quot.sound]` (`UnifiedPole.out`). It is one statement in two
coordinates.
- **`dictionary`.** `(q^s)^ρ = (q^ρ)^s`: the number-field point `x = q^s` at exponent `ρ` is the function-field eigenvalue
  `α = q^ρ` at degree `s`.
- **`pole_argument_exponent`, the function-field coordinate.** A bound `C (q^θ)^s` on `Σ c_i α_i^s` for every `s ≥ 1` gives
  `Re ρ_i ≤ θ`.
- **`windowed_pole`, the number-field coordinate.** A bound `C y^θ` on `Σ c_i y^{ρ_i}` for `y` in windows `[Y, Y^{1+δ}]`
  beyond every point gives `Re ρ_i ≤ θ`. Its hypothesis has exactly the shape of the record's windowed Landau step
  (`RH.WindowedLandau.lFunction_ne_zero_of_windows`), with `‖·‖` in place of a one-sided bound and a finite exponential sum in
  place of the explicit formula.
  - The proof: `exists_exp_injective` (a step `t`), `ofReal_mul_exp_cpow`, then `annihilate` on the points `Y e^{tk}` of one
    window.
- **`one_sided_fails`.** `−y²` meets a one-sided bound and has exponent `2`. The record's step uses a one-sided bound only
  through Landau's positivity; this is the one ingredient the finite form does not carry.

## Route

There is no route to the roots. The paper is about F_q[T]. Its link to the record is the mechanism (items 1 and 2), not a
statement any door applies.
