# The (2,3,n) ladder: geometric side of the Selberg trace formula, n -> infinity, against PSL2(Z) (2026-11-03)

Tom: "Gabriel's horn turning in on itself". Candidate F of `../FRAMING.md`. Lean: `TriangleGeometric.lean` (this folder;
intake, not built; checked with lean-lsp only, `lean_verify`: `propext`, `Classical.choice`, `Quot.sound`). Numerics:
`check_numbers.py`, `check_scattering.py` (`/usr/bin/python3 -I`, stdlib; outputs `*_out.txt`; the proposal is the first comment
block of each script, written before the run). Builds on `../../plans_2026-11-02/triangle_trace/EllipticLimit.lean`
(`ellipticKernel_limit`); Part 0 of the Lean file is a verbatim copy of that file's lines 8-715, because intake files are not
modules.

## 0. Result in one paragraph

With `g(u) = (1/2pi) int h(r) e^{-iru} dr` (so `g(0) = (1/2pi) int h`), `ellipticTerm m` the Selberg elliptic term of one point of
order `m` (section 1.2) and `D(r) = Re psi(1+ir) - Re psi(1/2+ir) - log pi`:

    [ identity(2,3,n) + E_2 + E_3 + E_n ] - [ identity(PSL2Z) + E_2 + E_3 ]  =  -(1/2n) int h r tanh(pi r) dr + int h E_n     (exact, every n)

    lim_n { int h (...) - g(0) log n }  =  -(1/2pi) int h(r) [ Re psi(1/2+ir) + log 2pi ] dr                                  (Lean, section 2)

    lim_n { int h (...) - g(0) log n }  -  [ -g(0) log 2 - (1/2pi) int h Re psi(1+ir) ]  =  (1/2pi) int h(r) D(r) dr            (Lean, section 2)

The order-2 and order-3 corners cancel exactly, the area deficit `-2pi/n` gives `-(1/2n) r tanh(pi r)` and dies like `1/n`, and the
order-`n` corner supplies the whole divergence `g(0) log n` and the finite part. **Normalisation warning (section 1.2):** the
`ellipticKernel` of `EllipticLimit.lean` is **twice** the Selberg elliptic term, so the divergence there ("2 g(0) log n") is
`g(0) log n` for the trace formula's term, and `ellipticKernel_limit` itself is unaffected (it is a statement about its own
`ellipticKernel`).

## 1. Step 0: conventions (written from memory; this repository has no copy of the sources)

Sources, by name: Hejhal, *The Selberg Trace Formula for PSL(2,R)*, vols. 1 and 2 (Springer LNM 548, 1976 and LNM 1001, 1983);
Iwaniec, *Spectral Methods of Automorphic Forms* (AMS, 2nd ed. 2002), Theorem 10.2 (the trace formula for cofinite `Gamma` with
cusps; Chapter 10); Venkov, *Spectral Theory of Automorphic Functions* (Kluwer / Proc. Steklov Inst. 1982, 1990). Page-level
citations were not checked. **Everything in section 1 is a convention to be matched against the book before it is cited;
nothing in the Lean file depends on the trace formula itself (it is not in Mathlib), only on the kernels as defined there.**

Common conventions. `Gamma` a Fuchsian group in `PSL2(R)`; eigenvalues `lambda_j = 1/4 + r_j^2` of `-Delta` on `L^2(Gamma\H)`,
`lambda_0 = 0` included (`r_0 = i/2`); `h` even, holomorphic in `|Im r| <= 1/2 + eps`, `h(r) = O((1+|r|)^{-2-eps})`;
`g(u) = (1/2pi) int h(r) e^{-iru} dr`.

### 1.1 Cocompact `Gamma` = Delta(2,3,n), `n >= 7`

    sum_j h(r_j)  =  (Area/4pi) int h(r) r tanh(pi r) dr
                   +  sum over elliptic classes of order m of  E_m(h)
                   +  sum over primitive hyperbolic classes {P} and k >= 1  of  (log N(P) / (N(P)^{k/2} - N(P)^{-k/2})) g(k log N(P)),

`Area = 2 pi (1 - 1/2 - 1/3 - 1/n) = 2 pi (1/6 - 1/n)` (n = 7: pi/21). One class of maximal elliptic subgroup of each order
2, 3, n.

### 1.2 The elliptic term, and the factor 2

Hejhal / Iwaniec: for one elliptic class of order `m`

    E_m(h) = sum_{k=1}^{m-1} 1/(2 m sin(pi k/m)) int h(r) e^{-2 pi k r/m} / (1 + e^{-2 pi r}) dr .

The even part of `e^{-2 pi k r/m}/(1+e^{-2 pi r})` is `cosh((pi - 2 pi k/m) r) / (2 cosh pi r)`, so for even `h`

    E_m(h) = int h(r) ellipticTerm m (r) dr,   ellipticTerm m (r) = sum_{k=1}^{m-1} cosh((pi - 2 pi k/m) r) / (4 m sin(pi k/m) cosh(pi r)).

The brief and `EllipticLimit.lean` write `1/(2 m sin)` with `cosh/cosh`, i.e. `ellipticKernel m = 2 * ellipticTerm m`
(Lean: `ellipticTerm m r = ellipticKernel m r / 2`, `ellipticTerm_eq`). Check that fixes the factor: for `h = 1`,
`int cosh(ar)/cosh(pi r) dr = 1/cos(a/2)` with `a = pi - 2 pi k/m`, `cos(a/2) = sin(pi k/m)`, so
`int ellipticTerm m = sum_k 1/(4 m sin^2(pi k/m)) = (m^2 - 1)/(12 m) = (m - 1/m)/12`, which is the heat-trace constant of a cone point
of order `m` (Kac / Dowker: `(4 pi^2 - alpha^2)/(24 pi alpha)` at `alpha = 2 pi/m`; also the Lefschetz fixed point count
`1/(4 sin^2(pi k/m))` on `S^2 / Z_m`). With `ellipticKernel` the value would be `(m^2-1)/(6m)`, twice too big. Numerical check
(`check_numbers_out.txt`, (i)): `int ellipticKernel_m dr = 0.25, 0.4444444444, 1.1428571429` for `m = 2, 3, 7`, equal to `(m^2-1)/(6m)`;
half of it equals `(m - 1/m)/12`.

### 1.3 `PSL2(Z)` = (2,3,infinity), one cusp, `Phi = (phi)`

`Area = pi/3`; elliptic orders 2 and 3 (the same `E_2`, `E_3`); hyperbolic term as in 1.1; cusp data
`phi(s) = Lambda(2s-1)/Lambda(2s)`, `Lambda(s) = pi^{-s/2} Gamma(s/2) zeta(s)`, `phi(1/2) = -1`. In Iwaniec's form (`Theorem 10.2`,
one cusp):

    sum_j h(r_j) + Cont(h) = (1/12) int h r tanh(pi r) dr + E_2(h) + E_3(h) + Hyp(h) + Par(h),
    Cont(h) = -(1/4pi) int h(r) (phi'/phi)(1/2 + ir) dr                       (continuous spectrum, spectral side),
    Par(h)  = -g(0) log 2 - (1/2pi) int h(r) psi(1 + ir) dr + c0 h(0),       c0 = (1/4)(1 - phi(1/2)) = 1/2  [Iwaniec, as I recall it].

The brief writes "h(0)/4" for the last term; I could not fix `c0` from memory (1/2 with `phi(1/2) = -1`, 1/4 if only the `I` part is
kept). It enters nowhere below except as a bare `-c0 h(0)`, which the `(2,3,n)` side does not produce at this order. All
claims below that involve `c0` are marked.
`phi'/phi(1/2 + ir)` is real: `|phi(1/2+ir)| = 1`, and numerically `-(1/4pi) phi'/phi` is the continuous density
(`check_scattering_out.txt`: `|phi| = 1.0000000000`, `phi'/phi` real to 1e-10).

## 2. What Lean proves (`TriangleGeometric.lean`, namespace `RH.Plans.TriangleGeometric`)

Definitions: `ellipticTerm m = ellipticKernel m / 2`; `identityKernel A r = A/(4 pi) * (r tanh(pi r))`;
`triangleArea n = 2 pi (1/6 - 1/n)`; `psl2Area = pi/3`; `triKernel n = identity(triangleArea n) + E_2 + E_3 + E_n`;
`pslKernel = identity(psl2Area) + E_2 + E_3`; `reDigammaHalf r = Re psi(1/2+ir)`, `reDigammaOne r = Re psi(1+ir)`,
`cuspDiff r = reDigammaOne r - reDigammaHalf r - log pi`, `cuspPsiTerm h = -g(0) log 2 - (1/2pi) int h reDigammaOne`.

| Statement | Lean name | Content |
|---|---|---|
| exact difference | `triKernel_sub_pslKernel` | `triKernel n r - pslKernel r = -(r tanh(pi r))/(2n) + ellipticTerm n r`, every `n`, `r` |
| area bookkeeping | `triangleArea_sub` | `Area(2,3,n) - Area(PSL2Z) = -2 pi/n` |
| pointwise limit | `triKernel_sub_limit` | `triKernel n r - pslKernel r - log n/(2 pi) -> -(Re psi(1/2+ir) + log 2 pi)/(2 pi)` |
| uniform bound | `ellipticKernel_dev_bound`, `triKernel_sub_bound` | `abs(K_n(r) - log n/pi) <= C + pi abs(r)/2`; `abs(triKernel n r - pslKernel r - log n/(2pi)) <= C + 2 abs(r)` for all `n`, `r` (via `K_n(r) = K_n(0) - defect`, `0 <= defect <= pi abs(r)/2`) |
| integrated limit | `triangle_geometric_limit` | `h`, `r h(r)` integrable (no evenness): `int h (triKernel n - pslKernel) - (log n/2pi) int h -> int h(r) (-(Re psi(1/2+ir) + log 2pi)/(2pi)) dr` |
| `r = 0` value | `cuspDiff_zero` | `cuspDiff 0 = 2 log 2 - log pi = log(4/pi)` |
| integrability | `integrable_h_reDigammaHalf`, `integrable_h_reDigammaOne`, `reDigammaOne_sub_half_bound` | `Re psi(1+ir) - Re psi(1/2+ir)` is bounded for `r != 0` (the two digamma series differ termwise by `<= 1/(2(n+1)^2)`); both `h Re psi` integrable for `h`, `r h` integrable |
| remainder against the cusp | `remainder_vs_cusp_unconditional` | `[int h (triKernel n - pslKernel) - g(0) log n] - cuspPsiTerm h -> (1/2pi) int h(r) cuspDiff(r) dr` |

Numerical receipt of the integrated limit (`check_numbers_out.txt`, (ii), `h = exp(-r^2/2)`, `K_n` summed exactly):
`D_n = -0.49583243, -0.49556596, -0.49554930` at `n = 50, 200, 800`, limit `-0.49554819`. Of `cuspDiff` (iii): `cuspDiff(0) =
0.2415644753 = log(4/pi)`; `cuspDiff(r) -> -log pi = -1.1447298858`; `Re psi(1+ir) - Re psi(1/2+ir) ~ 1/(8 r^2)` (`8 r^2 * diff =
1.000000` at `r = 1000`).

## 3. Step 2: comparison with the cusp's local term

Write `L(h) = -(1/2pi) int h [Re psi(1/2+ir) + log 2 pi]` (the `(2,3,n)` limit, Lean) and `Par` as in 1.3.

**3.1 Against the cusp's `psi` term (Lean).** Cusp: `-g(0) log 2 - (1/2pi) int h Re psi(1+ir)`. Ladder limit: `g(0) log n - (1/2pi) int h
[Re psi(1/2+ir) + log 2pi]`. The exact difference (the divergence aside) is

    (1/2pi) int h(r) [ Re psi(1+ir) - Re psi(1/2+ir) - log pi ] dr .

Two pieces: (a) the constant `-log pi`: `-g(0) log pi` (from `log 2pi - log 2`); (b) the shift `s = 1 -> s = 1/2` in `Re psi`, which is
`O(1/r^2)`, integrable, and has the classical representation (Gauss) `psi(1+z) - psi(1/2+z) = int_0^inf e^{-zt}/(e^{t/2}+1) dt`
(checked numerically at `r = 0, 1, 3`, `check_numbers_out.txt` (iv); not in Lean), hence
`(1/2pi) int h [Re psi(1+ir) - Re psi(1/2+ir)] dr = int_0^inf g(u)/(e^{u/2}+1) du`
(Gaussian `h`: `0.20202866` both sides). So the remainder is `int_0^inf g(u)/(e^{u/2}+1) du - g(0) log pi`; its value at `h`
concentrated at `r = 0` is `log(4/pi)`, and `D -> -log pi` at large `r`.

**3.2 What the accumulating spectrum must produce (needs the trace formula, 1.1 and 1.3; hyperbolic terms not controlled).** Let
`S_n(h) = sum_j h(r_j^{(n)})` for `Delta(2,3,n)`, `S_inf^disc(h)` the discrete spectrum of `PSL2(Z)`, `Hyp_n`, `Hyp_inf` the
hyperbolic terms. Subtracting the two trace formulas, the elliptic orders 2 and 3 and the identity-term main part cancel and

    S_n(h) - S_inf^disc(h) - [Hyp_n(h) - Hyp_inf(h)]  =  g(0) log n + L(h) - Par(h) + Cont(h) + o(1)           (n -> infinity)
                                                       =  g(0) log n + (1/2pi) int h D dr - c0 h(0) + Cont(h) + o(1).

Equivalently, against the *full* spectral side of `PSL2(Z)` (`S_inf^disc + Cont`) the ladder must add, besides the hyperbolic
difference,

    S_n(h) - [S_inf^disc(h) + Cont(h)] - [Hyp_n(h) - Hyp_inf(h)] = g(0) log n + (1/2pi) int h D dr - c0 h(0) + o(1)       [c0 unverified].

It is `D`, not `Re psi(1/2 + ir)` alone, that the spectrum must supply: the cusp's `psi(1+ir)` sits where the ladder has `psi(1/2+ir)`.

**3.3 The Gamma factor of the scattering term cancels the ladder's limit (hand derivation, one numerical check).** From
`Lambda(s) = Lambda(1-s)`: `Re phi'/phi(1/2+ir) = -4 Re Lambda'/Lambda(1+2ir)` and
`Lambda'/Lambda(1+2ir) = -(1/2) log pi + (1/2) psi(1/2+ir) + zeta'/zeta(1+2ir)`, hence

    Cont(h) = (1/2pi) int h(r) [ Re psi(1/2+ir) - log pi ] dr  +  (1/pi) int h(r) Re (zeta'/zeta)(1+2ir) dr
    (check_scattering_out.txt: phi'/phi = 0.70579167, -0.00508382, -7.57098110 at r = 1, 3, 7, equal to 2 log pi - 2 Re psi(1/2+ir) - 4 Re zeta'/zeta(1+2ir) to 8 digits).

The first term is exactly minus the ladder's limit up to a constant. Adding `L`:

    L(h) + Cont(h) = -g(0) log(2 pi^2) + (1/pi) int h(r) Re (zeta'/zeta)(1+2ir) dr ,

so the `Re psi(1/2+ir)` cancels, and the ladder minus the cusp's discrete spectrum satisfies

    S_n(h) - S_inf^disc(h) - [Hyp_n(h) - Hyp_inf(h)] = g(0) log(n/pi^2) + (1/2pi) int h Re psi(1+ir) dr + (1/pi) int h Re (zeta'/zeta)(1+2ir) dr - c0 h(0) + o(1).

Reading: after the hyperbolic difference is removed, the spectral side the accumulating `(2,3,n)` eigenvalues must reproduce is
(i) `g(0) log(n/pi^2)`, (ii) the cusp's own local kernel `+(1/2pi) Re psi(1+ir)` (sign reversed relative to `Par`, because the cusp's
parabolic term sits on the other side), and (iii) the prime side of the scattering term, `(1/pi) Re zeta'/zeta(1+2ir)`, on the line
`Re = 1`. Nothing in `L` carries `zeta` (as in `triangle_trace/VERDICT.md`); `zeta'/zeta` enters only through `Cont`, equivalently
through the spectrum, and nothing here says the `(2,3,n)` spectrum produces it. Formally `(iii) = -2 sum_m Lambda(m) m^{-1} g(2 log m)`
(von Mangoldt `Lambda(m)`; only conditionally convergent at `Re = 1`; the pole of `zeta'/zeta` at `r = 0` is the source of an
`h(0)`-type term, plausibly tied to `c0`; not worked out).

## 4. Corrections to the earlier notes, and what is not claimed

* `VERDICT.md` identifies the limit with `-(1/pi) Re (Gamma_C'/Gamma_C)(1/2+ir)`, `Gamma_C(s) = 2 (2pi)^{-s} Gamma(s)`. But
  `(Gamma_C'/Gamma_C)(s) = psi(s) - log 2pi`, while the Lean-proved limit has `psi(1/2+ir) + log 2pi`; they differ by `2 log 2pi`.
  The limit is the log-derivative of `(2 pi)^s Gamma(s)`, not of `Gamma_C`. (The Lean statement and the numerics agree with each
  other; only the verbal identification was off.)
* "2 g(0) log n" there is for `ellipticKernel`; for the trace formula's elliptic term it is `g(0) log n` (section 1.2).
* Not proved, not computed: the trace formula itself (any version); the hyperbolic terms `Hyp_n` and `Hyp_inf` and their difference
  (no claim about their size or limit; for `Delta(2,3,n)` the length spectrum changes with `n` and the groups are not commensurable
  with `PSL2(Z)` for `n >= 7`, to my knowledge, not checked); the constant `c0`; the interchange of the limit with the sum over
  hyperbolic classes; whether `S_n(h) - S_inf^disc(h)` has a limit at all (the identity above shows only that the other terms do, to the
  extent the trace formula applies to the `h` used).
* Hecke operators: `Delta(2,3,n)` is arithmetic only for Takeuchi's finite list (`n` in `{7, 8, 9, 10, 11, 12, 14, 16, 18, 24, 30}`, as in
  the brief; not rechecked), so for general `n` there is no Hecke algebra on the rungs and no Euler product to compare with; the primes
  can appear only in the limit, through section 3.3 (iii).
* The Lean file is a statement about kernels, with `h` general (no evenness, no analyticity). Using it inside the trace formula needs
  the trace formula's hypotheses on `h` (even, analytic strip, decay) in addition to `h`, `r h` integrable.

## 5. Files

* `TriangleGeometric.lean` (Part 0 verbatim copy of `EllipticLimit.lean` 8-715; Parts 1-5 new; no `sorry`/axiom/`native_decide`).
* `check_numbers.py`, `check_numbers_out.txt`; `check_scattering.py`, `check_scattering_out.txt`.
