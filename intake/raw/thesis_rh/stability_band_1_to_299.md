# Stability of the truncated Weil form on the band (1, 4.99] — a certified theorem

*2026-09-01. Ledger entries 2026-09-01a–h in `proof.md`. Receipts:
`sage/_out/255_levy_energy_identity.json`, `257_legendre_head_certificate.json`,
`258_ball_certificate.json` (+ `.stdout.txt`). Scripts `sage/255–258`.
§7–§9 added 2026-09-01/02 (259, 260; Lean reduction + 265).*

## 1. Statement

Notation is the tree's (`RiemannHypothesis/WeilForm.lean`). For `x > 1` a
*window at level x* is a `C^∞`, even `g : ℝ → ℝ` supported in
`(−log x/2, log x/2)`. With `ĝ(τ) = ∫ g(w) cos(τw) dw`,
`M₀(g) = ∫ g(w) e^{−w/2} dw`, `A_g(t) = ∫ g(w) g(w+t) dw`,
`k(τ) = Re ψ(¼ + iτ/2) − log π`, the truncated Weil form is

    W_x(g) = 2 M₀(g)² + (1/π) ∫₀^∞ ĝ(τ)² k(τ) dτ − 2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n).

**Theorem.** For every `x ∈ (1, 4.99]` and every window `g` at level `x`,
`W_x(g) ≥ 0`. (First certified on `(1, 2.99]`, §4; extended through the
teeth `n = 3, 4` in §7.)

Tier: the analytic reduction (§3) is classical and lives in the tree; the
finite certificate (§4) is a rigorous computation in arb ball arithmetic
(the standard of the sphere-packing numerics), single implementation with
internal gates and an independent cross-check. It is **not** the Riemann
Hypothesis: by `TheSwing.stability_iff_rh`, RH is the same statement for
every `x > 1`. Before today the unconditional band was `(1, 1.1925)`
(`TheSwingBathtub`); it now contains the first prime tooth.

## 2. What the numbers say (instrument 255, w-space form)

The exact rewrite (verified two ways to 4e-10 and 2e-13; now a kernel theorem, `LevyEnergy.arch_eq_levy`, with the ground-state form `LevyEnergy.weilForm_eq_ground_state`, pure trio)

    (1/π)∫₀^∞ ĝ² k = k(0)‖g‖² + ∫₀^∞ ρ(u) (‖g‖² − A_g(u)) du,
    ρ(u) = 2e^{−u/2}/(1 − e^{−2u}),   k(0) = ψ(¼) − log π = −5.372164…,

together with `−2ΛA = 2Λ(‖g‖² − A) − 2Λ‖g‖²`, puts `W_x` in the form
*pole square + positive jump energy − explicit scalar*:

    W_x(g) = 2M₀(g)² + E_x(g) + (k(0) − 2S_x)‖g‖²,   S_x = Σ_{n≤x} Λ(n)/√n,

`E_x ≥ 0`. Stability at level `x` is the ground-state bound
`inf_g [2M₀² + E_x(g)]/‖g‖² ≥ 2S_x − k(0)`. Rayleigh–Ritz in the even
cosine basis (Gram diagonal, no conditioning issue; upper bounds on the
true minimum, converged in N):

| x    | λ_min full | λ_min without primes | comment |
|------|-----------:|---------------------:|---------|
| 1.05 | 1.61e+0    | 1.61e+0              | |
| 1.19 | 5.45e-1    | 5.45e-1              | bathtub threshold sits far from the true failure |
| 2.0  | 1.339e-3   | 1.339e-3             | comb = 0 exactly at x = 2 |
| 2.2  | 2.32e-4    | 8.38e-4              | |
| 2.3  | 8.80e-5    | **−5.97e-4**         | the vacuum fails; the prime 2 carries the form |
| 2.5  | 1.04e-5    | −1.02e-2             | |
| 2.9  | 1.83e-7    | −5.80e-2             | |
| 3.0  | 6.34e-8    | −7.39e-2             | mpmath, 30 digits |
| 4.0  | 1.03e-12   | −0.240               | mpmath, 30 digits |
| 5.0  | 1.45e-17   | −0.373               | mpmath, 30 digits |

The pole + archimedean energy alone stops paying `|k(0)|` between `x = 2.2`
and `2.3` (`x_vac ≈ 2.25`); beyond that level a prime is necessary for
stability. The full minimizer is nearly orthogonal to each of its own
prime-power shifts (`A_g(log n) ≈ 0.4 % ‖g‖²`); the residual margin decays
by ≈ 4.5–4.8 decades per unit `x` (the compressed radical of the Weil form).
A scalar-only criterion (`k(0) + ∫_L^∞ ρ ≥ 0`, no shape information) gives
a third unconditional band `(1, 1.0894)`.

## 3. The reduction (classical; each step names its in-tree lemma)

Fix `x₁ ∈ [2, 3)`, `a = log x₁ / 2`, `I = [−a, a]`, `S = log 2/√2`.

**(R1) One level covers the band.** For `x ≤ x₁` and `g` a window at level
`x`: `g` is a window at level `x₁` (support monotone), and
`W_x(g) = W_{x₁}(g)`. For `2 ≤ x`: `⌊x⌋ = ⌊x₁⌋ = 2`, the combs coincide.
For `x < 2`: `primeComb x g = 0` (empty), and `A_g(log 2) = 0` because the
support diameter `log x < log 2` (`NarrowWindowGate.autocorr_eq_zero_of_shift_ge`).

**(R2) The collapse.** `W_{x₁}(g) = 2M₀² + (1/π)∫₀^∞ ĝ² m(τ) dτ`,
`m = k − 2S cos(τ log 2)` (`Collapse.weilForm_eq_diagonal_plus_pole`).

**(R3) The far band is floored.** Fix `T > 0` and `μ := k(T) − 2S`. On
`[T, ∞)`, `m ≥ μ` (`ArchKernel.archKernel_strictMonoOn`, `|cos| ≤ 1`), and
`(1/π)∫_T^∞ ĝ² = ‖g‖² − (1/π)∫₀^T ĝ²` (`TheSwing.window_plancherel`). Hence

    W_{x₁}(g) ≥ R(g) := 2M₀(g)² + μ‖g‖² + (1/π)∫₀^T ĝ(τ)² (m(τ) − μ) dτ.

**(R4) R is a bounded form on L²_even(I).** `|R(g) − μ‖g‖²| ≤
(2‖cosh(·/2)‖²_{L²(I)} + max_{[0,T]}|m − μ|)‖g‖²`. Windows are dense; the
even Legendre polynomials `φ_j(w) = P_{2j}(w/a)` are a complete orthogonal
system of `L²_even(I)` with `G_jj = ‖φ_j‖² = 2a/(4j+1)`. So `R ≥ 0` on all
windows follows from `R ≥ 0` on finite Legendre combinations, i.e. from
positive semidefiniteness of every finite section of the infinite matrix

    M = μG + 2PPᵀ + B,   P_j = ⟨φ_j, cosh(·/2)⟩,   B_ij = (1/π)∫₀^T (m − μ) φ̂_i φ̂_j dτ,

equivalently of `M̃ = G^{−1/2} M G^{−1/2} = μ I + 2P̃P̃ᵀ + B̃`.

**(R5) Elementary tail bounds.** By Rodrigues' formula and `n` integrations
by parts, `|∫_{−1}^1 P_n(s) f(s) ds| ≤ 2 max|f^{(n)}| / (2^n n!)`. With
`f(s) = cos(aτs)` and `f(s) = cosh(as/2)`:

    |φ̂_j(τ)| ≤ 2a (aτ/2)^{2j} / (2j)!,      |P_j| ≤ 2a (a/4)^{2j} cosh(a/2) / (2j)!.

Also `φ̂_j(τ) = 2a(−1)^j j_{2j}(aτ)` (spherical Bessel), `|φ̂_j| ≤ 2a`.
For `j ≥ J` these give, in the orthonormal metric, `‖P̃_tail‖² ≤ Σ_{j≥J}
P_j²(4j+1)/(2a)`, `Σ_{i,j≥J}|B̃_ij| ≤ (M_m T/π)(Σ_{j≥J} q_j √((4j+1)/2a))²`
with `q_j = 2a(aT/2)^{2j}/(2j)!`, `M_m = max_{[0,T]}|m − μ|`, and
`‖B̃_{block,tail}‖_F ≤ (M_m T/π)·2a·√(Σ_{i<J}(4i+1)/2a)·Σ_{j≥J} q_j√((4j+1)/2a)`.
So the tail block satisfies `M̃_tt ⪰ (μ − δ_t) I`, `δ_t = 2‖P̃_t‖² +
Σ|B̃_tt|`, and the block–tail coupling has norm `≤ C := 2‖P̃_B‖‖P̃_t‖ +
‖B̃_Bt‖_F`.

**(R6) The 2×2 Schur step.** If the `J×J` block satisfies `M̃_BB ⪰ λ I`
with `λ > 0`, and `μ − δ_t > 0`, and `λ(μ − δ_t) > C²`, then for all
finitely supported `(u, v)`: `⟨u,M̃_BB u⟩ + 2⟨u, C v⟩ + ⟨v, M̃_tt v⟩ ≥
λ‖u‖² − 2C‖u‖‖v‖ + (μ−δ_t)‖v‖² ≥ 0`. Hence `M̃ ⪰ 0`, `R ≥ 0`, and by
(R3), (R1) the theorem.

## 4. The certificate (instrument 258)

Parameters: `T = 45` (so `μ = 0.98850670…`), arb precision 200 bits,
Clenshaw–Curtis with 161 nodes on 23 equal pieces of `[0, 45]`.

* `m(t)` is evaluated through the holomorphic `F(t) = [ψ(¼+it/2) +
  ψ(¼−it/2)]/2 − log π` (equal to `k` on the real axis; poles at
  `Im t = ±½, ±5/2, …`); `φ̂_j` through arb's `J_{2j+½}`, with the gate
  `φ̂_3(7.3)` = rigorous direct integral (balls overlap).
* The CC weights are computed in balls and validated by exact integration
  of `s^m`, `m ≤ 160` (max deviation 2e-46): interpolatory quadrature on the
  CC nodes is unique, so they are the CC weights.
* Error per piece: the integrand is analytic in the Bernstein ellipse of
  parameter `ρ = 3/2` (semi-minor axis `0.978·0.4167 = 0.407 < ½`), and
  `|error| ≤ (64/15) M ρ^{−N}/(ρ²−1)` (Trefethen, SIAM Rev. 2008, Thm 4.5)
  with `M ≤ sup_ellipse|m−μ| · (2a cosh(a·0.407))²`; the sup is a ball
  bound over 24×4 sub-boxes (recursively refined). Resulting per-entry
  radii `≤ 8.2e-20`.
* Block positivity: `V` = float eigenvectors of the midpoint matrix;
  `VᵀV` diagonally dominant in balls (so `V` is invertible); Sylvester's law
  turns `M̃_BB − λ I ⪰ 0` into `Vᵀ(M̃_BB − λI)V ⪰ 0`, certified by
  Gershgorin in balls.

| x₁   | J  | λ_cert (block) | Gershgorin slack | δ_t     | coupling C | Schur: λ(μ−δ_t) vs C² |
|------|----|---------------:|-----------------:|--------:|-----------:|-----------------------|
| 2.4  | 24 | 2.0332e-5      | +4.1e-7          | 1.9e-22 | 1.6e-8     | 2.010e-5 > 2.6e-16 ✓ |
| 2.9  | 32 | 1.0714e-7      | +2.2e-9          | 1.4e-35 | 6.4e-15    | 1.059e-7 > 4.0e-29 ✓ |
| 2.99 | 32 | 2.4371e-8      | +5.0e-10         | 5.3e-34 | 4.0e-14    | 2.409e-8 > 1.6e-27 ✓ |

Cross-check: the float minimum of the block midpoint reproduces the
independent numpy Gauss–Legendre computation of instrument 257 to five
digits (2.07464e-5 at 2.4; 1.09330e-7 at 2.9), and 257's `R`-form minima
sit within 6 % of the full-form minima of 255, so the far-band floor
loses almost nothing.

## 5. Error budget and honest limits

* Every number entering (R6) is a ball; comparisons use lower/upper ends.
* Assumed theorems: Rodrigues/integration by parts (R5); Trefethen's
  Clenshaw–Curtis ellipse bound; Sylvester's law of inertia; Gershgorin;
  completeness of Legendre polynomials in `L²(I)`; the in-tree lemmas named
  in (R1)–(R3).
* Done in Lean (`RiemannHypothesis/StabilityBand.lean`, pure trio, built
  `--old`): (R1) as `weilForm_eq_level`, (R3) as `weilForm_ge_headForm`, and
  `stability_band_of_certificate : HeadCertificate x₁ T → ∀ x ∈ (1, x₁],
  ∀ g, IsWindow x g → 0 ≤ weilForm x g`, where `HeadCertificate x₁ T` is
  exactly the statement 258 certifies. (R4)–(R6) and the block computation
  are not kernel-checked. *[2026-09-02: (R4)–(R6) are now kernel-checked in
  the Taylor-tail form of §9; only the block computation remains outside.]*
* Not yet done: an independent re-implementation of 258 (the numbers are
  gated internally and against 257, but one code base).
* What it is not: RH. Every finite band is finite work; the `∀x` statement
  is the price. The next gate is `x = 3` (the `n = 3` tooth), then `x = 4`
  (`n = 4`) and `x = 5`; the margins there are `6e-8 … 1.4e-17`, which
  needs `T ≈ 500`, blocks of a few hundred Legendre modes and ≈ 256-bit
  balls — heavier, same method.

## 6. Where it sits in the record

* `TheSwing.exists_stability_region_unconditional`, `TheSwingBathtub.
  exists_stability_region_bathtub_unconditional`: `(1, X₀)`, `(1, X₁)`,
  `X₁ ≈ 1.1925`, pure trio. The exhaustion theorem there is respected: this
  proof uses window-shape information (the head operator on a finite block),
  exactly what the envelope class cannot see.
* `NarrowWindowClosed.exists_narrowWindow_stable`: one prime-blind window
  for all `x ≥ 2`. Today's theorem is the `∀`-window statement up to 2.99.
* Connes–Consani (Selecta 2021, Thm 7.1 as quoted in Connes 2026 §7.2):
  archimedean positivity on `[2^{−1/2}, 2^{1/2}]` for test functions with
  vanishing pole terms. Today's band contains that case (x = 2, all
  windows, pole included) and continues through the first prime.

## 7. Extension past the first tooth: (1, 4.99] (H-259, script 259)

`StabilityBand.stability_band_of_certificate'` (pure trio) covers any
`x₁ > 1` from one level, via `TowerLimitClosed.weilForm_eq_of_le` (a
level-`x` window's comb never grows). Script `259_ball_certificate_multi.sage`
is 258 with the general comb, arbitrary `T`, `J`, precision, node count,
and 60-digit mpmath eigenvectors when the floor is below `1e-9`.

| x₁ | teeth | T | J | bits (Bessel) | λ_cert | slack | radii | C | Schur |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 3.5 | 2,3 | 70 | 50 | 200 (419) | 8.65e-11 | 1.8e-12 | 4.3e-21 | 4.4e-18 | 1.4e-11 > 2e-35 ✓ |
| 3.99 | 2,3 | 150 | 90 | 200 (419) | 4.85e-13 | 1.1e-13 | 6.8e-18 | 5.2e-14 | 4.5e-13 > 2.7e-27 ✓ |
| 4.99 | 2,3,4 | 300 | 200 | 256 (681) | 7.91e-18 | 1.6e-19 | 2.5e-27 | 1.5e-26 | 7.3e-18 > 2.1e-52 ✓ |

Three method facts learned on the way, each recorded in the ledger
(2026-09-01m):

* **The far-band floor loses a `T`-dependent fraction of the margin.** The
  R-form keeps 85 % at (2.4, T=45), 33 % at (3.5, 70), less than nothing at
  (3.99, 70) and (4.99, 150), about 55 % at (3.99, 150) and (4.99, 300).
  `T` has to grow well beyond the `μ > 0` requirement.
* **Pole coefficients by the exact series**, not by rigorous integration:
  `P_j = a·2^{2j+1} Σ_{k≥j} (a/2)^{2k} (k+j)! / ((k−j)! (2k+2j+1)!)` (radius
  `1e-58`); the Bonnet recurrence on complex boxes blows up near degree 180.
* **Bessel factors need two evaluations.** arb's `J_ν` loses precision
  catastrophically at low order and large argument (`J_{½}` at `z = 156`:
  radius `1e-10` even at 681 bits) and at high order with too few bits
  (`ν ≈ 180`, `z ≈ 104`: `3e-3` at 200 bits, `6e-147` at 400). The script
  evaluates at `prec + 1.5·aT + 64` bits, both by arb and by the sin/cos
  recurrence `j_{n+1} = (2n+1)/z·j_n − j_{n−1}` (stable for `n ≲ z`), and
  keeps the tighter ball.

The cost of the method is super-exponential in `x`, like the margin: `μ > 0`
needs `k(T) > 2S_x ≈ 4√x`, i.e. `T ≳ 2π e^{2S_x}`, and the block size scales
with `aT/2`. At `x ∈ [5, 7)` this means `T ≈ 600–1000`, `J ≈ 400–700`; the
`n = 7` tooth pushes `T` past 2000.

## 8. The σ-face (H-260, script 260)

On the certified minimizers the tilted functional `F_x(τ) = W_x(g·e^{τw})`
(pole pair, full transform square, tilted autocorrelation) is even in `τ`
to quadrature precision and has curvature `F″(0)/‖v‖² = 3.6e-3, 8.6e-4,
4.1e-4, 2.6e-4, 1.9e-4, 1.5e-4, 1.7e-4` at `x = 2, 2.5, 3, 3.5, 4, 4.5, 5`,
identical on the τ-side and w-side routes. The knife collapses along `x`
(fourteen decades) but the σ-curvature floor stays near `1.5e-4`: the
pinning lemma's quantitative face is not the knife law.

## 9. The reduction in the kernel (2026-09-02; ledger 2026-09-02a–e; Lean `TaylorTails`, `WindowL2`, `FiniteCertificate`; script 265)

Until 2026-09-01 the named Prop `HeadCertificate x₁ T` (`R ≥ 0` on every
window) was discharged only by the Sage computation of §4, whose complement
and tail bounds (R4)–(R6) lived in Sage. Three Lean files (all pure trio,
built `--old`, own `#print axioms`) now carry (R4)–(R6) in the kernel, in a
form that replaces the Legendre/Rodrigues tail by Taylor tails (Mathlib has
no Legendre polynomials; it has `Real.hasSum_cos`, `Real.hasSum_cosh`):

* **`TaylorTails.lean`.** For `z² ≤ (2J+1)(2J+2)/2`,
  `|cos z − Σ_{k<J}(−1)^k z^{2k}/(2k)!| ≤ 2z^{2J}/(2J)!` and
  `0 ≤ cosh z − Σ_{k<J} z^{2k}/(2k)! ≤ 2z^{2J}/(2J)!` (termwise geometric
  domination of the tail by ratio ½; no derivatives).
* **`WindowL2.lean`.** The window as an element of `L²(I)`,
  `I = [−a, a]`; `M₀(g) = ⟪g, cosh(·/2)⟫` (evenness), `ĝ(τ) = ⟪g, cos τ·⟫`,
  `‖g‖²_{L²(ℝ)} = ‖g‖²_{L²(I)}`; the head form is the quadratic form
  `Q(v) = 2⟪v, cosh(·/2)⟫² + μ‖v‖² + (1/π)∫₀^T ⟪v, cos τ·⟫²(m−μ)` on ALL of
  `L²(I)`, with its `τ`-integrand continuous for every `v`
  (`continuous_of_dominated`), so `Q` is a genuine integral, never the
  Bochner `0`-default; `Q(v+w) = Q(v) + 2B(v,w) + Q(w)`.
* **`FiniteCertificate.lean`.** `K_J = span{w^{2k} : k < J} ⊂ L²(I)` is
  finite-dimensional, hence complete, hence has an orthogonal projection;
  the Taylor polynomials of `cos(τ·)` and `cosh(·/2)` lie in `K_J`, so on
  `K_Jᗮ` the two kernels are seen only through their tails:
  `|⟪v, cos τ·⟫| ≤ ‖v‖·εc`, `|⟪v, cosh(·/2)⟫| ≤ ‖v‖·εh`, with
  `εc = √(2a)·2(Ta)^{2J}/(2J)!`, `εh = √(2a)·2(a/2)^{2J}/(2J)!`. On `(0, T]`,
  `|m(τ) − μ| ≤ M̄ := max(k(T) − k(0), 4·combMass x)` (monotone `k`,
  `|D_x| ≤ combMass`). With `C = 2√(2a)cosh(a/2)·εh + T√(2a)·εc·M̄/π` and
  `δ = T·εc²·M̄/π`: `B(P, R) ≥ −C‖P‖‖R‖` and `Q(R) ≥ (μ − δ)‖R‖²` for
  `P ∈ K_J`, `R ∈ K_Jᗮ`; the Schur step `A ≥ 0, D ≥ 0, B² ≤ AD ⟹
  As² − 2Bst + Dt² ≥ 0` closes it.

**Theorem (`FiniteCertificate.headCertificate_of_finite`, pure trio).**
Let `x > 1`, `T > 0`, `J ∈ ℕ`, `λ ≥ 0`, `a = log x/2`. If
(hJ) `(Ta)² ≤ (2J+1)(2J+2)/2`, (hJh) `(a/2)² ≤ (2J+1)(2J+2)/2`,
(hK) `∀ p ∈ K_J, λ‖p‖² ≤ Q(p)`, (hδ) `δ ≤ μ`, (hS) `C² ≤ λ(μ − δ)`,
then `HeadCertificate x T`; and (`stability_band_of_finite`) then
`∀ y ∈ (1, x], ∀ g, IsWindow y g → 0 ≤ W_y(g)`.

So the `∀`-window statement is reduced, in the kernel, to a
`J`-dimensional matrix inequality (hK — the Legendre pencil of §4 on the
same space `K_J`) and two real comparisons (hδ, hS) with explicit
constants. The only difference from §4 is the tail route: Taylor instead
of Rodrigues, which costs a larger `J` (`(2J)! ≫ (Ta)^{2J}`, i.e.
`2J ≳ e·Ta`).

**Discharge (script `265_lean_hypotheses_certificate.sage`, receipts
`_out/265_*`).** The script imports 259's block (the certified `λ` on
`K_J`) and evaluates `εc, εh, M̄, C, δ` exactly as the Lean file defines
them, as arb balls at 200 bits, comparing ball ends; an independent mpmath
evaluation (30 digits, separate sieve and digamma) reproduces every
constant to all 15 printed digits.

| x₁ | T | J | λ_cert (hK) | (Ta)² ≤ bound (hJ) | μ | M̄ | εc | C | δ | λ(μ−δ) vs C² (hS) | all five |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---|---|
| 2.99 | 45 | 45 | 2.4371e-8 | 607.3 ≤ 4186 | 0.98851 | 7.3409 | 2.53e-13 | 2.78e-11 | 6.7e-24 | 2.409e-8 ≥ 7.72e-22 ✓ | **✓** |
| 3.5 | 70 | 70 | 8.6493e-11 | 1922.53 ≤ 10011 | 0.16178 | 7.78279 | 1.23e-11 | 2.39e-9 | 2.6e-20 | 1.399e-11 ≥ 5.75e-18 ✓ | **✓** |
| 3.99 | 150 | 160 | 6.0678e-13 | 10771.1 ≤ 51681 | 0.92393 | 8.54493 | 1.61e-19 | 7.75e-17 | 1.0e-35 | 5.606e-13 ≥ 6.00e-33 ✓ | **✓** |
| 4.99 | 300 | 345 | 7.9090e-18 | 58136.6 ≤ 239086 | 0.92393 | 9.23808 | 1.50e-17 | 1.68e-14 | 2.0e-31 | 7.307e-18 ≥ 2.84e-28 ✓ | **✓** |

(The first attempt with 64 Clenshaw–Curtis nodes failed the block —
per-entry radius 6.5e-3, Gershgorin −81 — exactly the falsifier registered
before the run; at 160 nodes the radii are 8.2e-20 and the block floor is
the one 258 certified at `J = 32`, to eight digits. The 4.99 run, `J = 345`,
prec 256, N 200, took 20 minutes and reproduces 259's floor 7.909e-18
exactly.) So the whole band `(1, 4.99]` of §7 now rests on the kernel
reduction; the Rodrigues tail route of §3–§4 is no longer load-bearing.

**Brick (E), `MatrixBlock.lean` (pure trio).** `hK` is further rewritten as
a literal `J × J` matrix inequality: `∀ c : Fin J → ℝ, λ·cᵀGc ≤ cᵀMc` with
`G_{jk} = ∫_I w^{2j+2k}` and `M_{jk} = 2M₀(w^{2j})M₀(w^{2k}) + μG_{jk} +
(1/π)∫₀^T ĉ_j ĉ_k (m − μ)`, `ĉ_j(τ) = ∫_I w^{2j} cos τw`
(`blockMat_eq`, `block_of_matrix`, `headCertificate_of_matrix`,
`stability_band_of_matrix`). What sits outside the kernel is a pencil of
elementary integrals and two real comparisons.

**What this is and is not.** For `x ∈ (1, 4.99]` the theorem of §1 now
rests on: in-tree Lean (all of (R1)–(R6), the tails, the complement, the
`|m − μ|` bound, the Schur step, and at the four levels the Taylor ranges;
pure trio), plus one ball-certified pencil (45, 70, 160, 345 dimensional)
and two ball comparisons per level (Computation-grade). It is still a
band: the block floor `λ(x)` follows the knife law `≈ 10^{−5(x−1.5)}` and
the required `J` grows like `e·T·a` with `T ≳ 2πe^{2S_x}`, so the finite
certificates cannot reach every `x`; the `∀x` statement — RH — is the
price, unchanged.
