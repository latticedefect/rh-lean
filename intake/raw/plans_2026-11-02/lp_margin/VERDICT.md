# VERDICT: the Lax-Phillips decay margin is not the Weil form, and it is not a new positivity (2026-11-02)

Tom: "there has to be something that unlocks here" -> "go for it".
Files in this folder: `LPMargin.lean` (module `RH.Plans.LPMargin`, complete proofs, every theorem depends only on
`propext, Classical.choice, Quot.sound`, checked with `lean_verify`; imports Mathlib and
`Definitions.Def_RH_Thesis_WeilForm` only), `lpmargin_numerics.py` (stdlib only, ~2 s), `numerics_output.txt`, this file.
`sh scripts/forbidden-scan.sh`: clean. No `lake build` run, nothing outside this folder written.

## One line

**Q is not W in disguise, and it is not a positivity statement at all.** As written (`Re<Bf,f> <= -1/4 ||f||^2`)
it is false for every Lax-Phillips system and every `a > 0`, RH or not, because the cusp outflow is rank one. The repaired
statement (a bounded Lyapunov weight) fails exactly at `a = 1/4` even under RH. What survives is the spectral statement,
which is von Koch's `psi(x) - x << x^{1/2+eps}` in a new costume: the same wall, no unlock.

## 1. Setup (what is the throat flow)

* Wave equation `u_tt = -(Delta - 1/4)u` on `Gamma\H`. In the cusp `u = y^{1/2} v(r,t)`, `r = log y`, the constant term
  satisfies `v_tt = v_rr`: the wave group `U(t)` is translation in `r`. `D+` / `D-` = data supported in `r > a` / `r < -a`,
  outgoing / incoming; `K = (D+ + D-)^perp`; `Z(t) = P_K U(t)|_K`.
* The BK throat flow `D_x: y -> e^x y` (geodesic flow on the imaginary axis, `BKModular.lean`) is this `r`-translation
  and nothing else: it is the free part. With the Fricke-fixed point `i` as a Dirichlet wall (phase `-1`) `Z(t)` is nilpotent
  (a half-line of finite length). The arithmetic enters only through the wall phase `phi(1/2 + ik)`; `phi(1/2) = -1`
  (`tendsto_phi_half`) says the modular surface looks like the Dirichlet wall at low energy and differs by arithmetic.
* Spectral side: `K` is the model space `H^2(Re w > 0) (-) Theta H^2`, `Theta(w) = phi(1/2 + w)(w - 1/2)/(w + 1/2)`
  (the factor removes the pole of `phi` at `s = 1`, the constant function). Zeros of `Theta` are `w_j = rho_j/2`;
  eigenvectors of `Z` are the reproducing kernels `k_j(w) = 1/(w + conj w_j)`, `Z(t) k_j = e^{-conj(w_j) t} k_j`,
  `<k_i,k_j> = 1/(w_j + conj w_i)`. This is Lax-Phillips plus Beurling-Lax; it is **assumed**, not proved (it is the open
  `laxPhillips_modular_exists` and more). Numerical support: `|Theta|` agrees with the Blaschke product over the first 150
  zero pairs to within 2% at four test points (section 3 of the output).

## 2. The margin form, derived

For `f = sum c_i k_i`:

* `-2 Re<Bf,f> = |sum_i c_i|^2` (**`flux_identity`**). The cusp flux is a point evaluation, rank one:
  it is `|y(0)|^2` for the output signal `y(u) = sum c_i e^{-conj(w_i) u}`.
* `||f||^2 = int_0^inf |y(u)|^2 du` (**`energy_eq_integral`**, observability).
* So `Q_a(f) = -Re<Bf,f> - a||f||^2 = 1/2 |sum c_i|^2 - a ||f||^2` (**`margin_eq`**).
* Diagonal: `Q_a(k_j) = (Re w_j - a)/(2 Re w_j)` (**`margin_single`**, **`margin_single_nonneg_iff`**): on a resonance
  state the margin is RH for that zero, `Re w_j >= a`. For `a = 1/4` it vanishes exactly on the line.
* Spectral variables on the line, `w_j = 1/4 + i delta_j`, `u_ij = 2(delta_i - delta_j) = gamma_i - gamma_j`:
  **`margin_line`**: `Q_{1/4}(sum c_j k_j) = 1/2 sum_{i,j} c_i c_j u_ij^2/(1 + u_ij^2)` (real `c`).
  Kernel `u^2/(1+u^2) = 1 - 1/(1+u^2)`: flux minus the Poisson-Cauchy Gram. It vanishes at `u = 0`.

### Q is indefinite (not RH-dependent)

**`margin_pair_neg`**: for every `a > 0` and any two distinct resonance data with `Re w_i > 0`, the state `k_0 - k_1` has
zero flux and `Q_a < 0` (`energy_pair_pos`: `||k_0 - k_1||^2 > 0`). Any `Z` whose spectrum has two points inherits this, so
the margin cannot hold in the energy norm for any `a > 0`. (Rank-one dissipation cannot dominate a positive definite Gram.)
The right object is a Lyapunov weight `P` with `PB + B*P <= -2aP`, i.e. `||Z(t)|| <= M e^{-at}`.

### The Lyapunov repair, and where it breaks (paper, numerics)

* With `P_a = int_0^inf e^{2at} Z(t)^* Z(t) dt` positivity is free (it is an integral of squares); the content is convergence.
  Given eventual compactness of `Z` (Lax-Phillips, quoted in `NOTES.md`, not rechecked) `omega_0 = s(B)`, so
  `P_a` exists for all `a < 1/4` iff RH. Positivity carries nothing; growth carries RH.
* **At `a = 1/4` it fails under RH.** Spectral projection norm onto `k_j`:
  `kappa_j = 1/(2 Re w_j |Theta'(w_j)|) = |Lambda(rho+1)| / (|b(w_j)| |Lambda'(rho)|)`,
  `b(w) = (w-1/2)/(w+1/2)`. If `sup_t e^{t/4}||Z(t)|| = M < infinity` and all `Re w_j = 1/4`, then `C(t) = e^{t/4}Z(t)`
  acts on `k_j` by the unimodular `e^{i eta_j t}`, and the mean `(1/T) int_0^T e^{-i eta_j t} C(t) dt` tends to the
  projection on finite combinations, so `kappa_j <= M` for all `j`. But
  `kappa_j = pi^{-1/2} |Gamma(3/4 + i gamma/2)/Gamma(1/4 + i gamma/2)| |zeta(3/2 + i gamma)| / (|b(w_j)| |zeta'(rho)|)`
  `>> gamma^{1/2} / gamma^{1/6+eps}` (Weyl bound for `zeta'(rho)`; `|zeta(3/2+i gamma)| >= zeta(3)/zeta(3/2) = 0.46`).
  A multiple zero means a Jordan block, worse. So **`sup_t e^{t/4}||Z(t)|| = infinity` under RH, and if RH fails a zero off
  the line already breaks the rate.** Hence `||Z(t)|| <= M e^{-t/4}` is false unconditionally, and `rh_iff_LP_decay` is
  purely spectral-radius content (the rates `1/4 - eps` hold under RH with `M_eps -> infinity`).
  Numerics (`numerics_output.txt` section 3): `kappa_true` over the zeros, mean / max by range:
  gamma 14-50: 1.15 / 1.29; 53-143: 1.45 / 1.91; 146-237: 1.76 / 2.45; 238-396: 2.04 / 3.38; 398-542: 2.34 / 4.67;
  544-680: 2.58 / 5.51. The formula matches the finite Blaschke product to 0.3%-2% (e.g. j=1: 1.0343 vs 1.0317;
  j=140: 1.973 vs 1.934). Honest caveat: growth is slow in range (`|zeta'(rho)|` also grows, mean ~ polylog); the
  unboundedness is the Weyl argument, the numerics only show the trend. The largest eigenvalue of the Gram
  (`G_ij = 2/(1+i(gamma_i-gamma_j))`) on the first `N` zero pairs: 3.13, 3.79, 4.60, 5.57, 6.60 for `N = 5,10,20,40,80`,
  about `1.8-1.9 log(gamma_N/2pi)`: the energy norm and the zero-diagonal norm are not equivalent.

## 3. Comparison with the Weil form

Take the zero-sampled state of a Weil window: `f_g = sum_rho ghat(gamma_rho) k_rho` (`c_j = ghat(gamma_j)` real, RH on the
range). Define the arithmetic function (explicit-formula trace along translates)

`W_g(u) = sum_rho ghat(gamma_rho) cos(gamma_rho u)` `= Phi_u(i/2) + Phi_u(-i/2) + (1/2pi) int Phi_u k - 2 sum Lambda(n) n^{-1/2} h_u(log n)`,
`Phi_u = ghat cos(u .)`, `h_u = (g(.+u)+g(.-u))/2`. Then (all but the first are exact algebra or Lean theorems):

| quantity | value | status |
|---|---|---|
| Weil form `W(g)` = sealed `weilForm`, `x = infinity` | `sum_rho ghat(gamma_rho)^2 = sum c_j^2` = diagonal = Bohr mean `lim (1/S) int_0^S W_g(u)^2 du` | `W = sum ghat^2` to <= 1e-12 on 5 Gaussians; linear formula at translates to 1e-14 on 6 cases; Bohr mean (S=600) to 4e-4 |
| cusp flux `F(g)` | `(sum c_j)^2 = W_g(0)^2` = (Weil linear functional)^2 | exact |
| LP energy `E(g) = ||f_g||^2` | `2 int_0^inf e^{-u} W_g(u)^2 du` (Abel mean) `= 2 sum_{ij} c_i c_j/(1+(gamma_i-gamma_j)^2)` | `energy_eq_integral`; numerics agree to 1e-6 |
| margin `Q(f_g) = F/2 - E/4` | `1/2 sum c_i c_j u_ij^2/(1+u_ij^2)`: **no diagonal** | `margin_line` |

So LP and Weil are two functionals of the SAME arithmetic function `W_g`: Weil's is its Bohr mean (needs the zeros
on the line to be a mean square), LP's energy is its Abel mean, the margin compares the Abel mean with the value at the
origin. The difference `E - 2W = 2 sum_{i != j} c_i c_j/(1+u_ij^2)` is the Poisson-Cauchy pair-correlation of the zeros
(a Montgomery-type pair-correlation sum with Poisson weight `2/(1+u^2)`). It is the same size as `W`: the zero density is `log(gamma/2pi)/2pi`, the kernel
has mass `2pi`.

Numerics (`numerics_output.txt` section 2, Gaussian windows `ghat` centred at `T`, width `1/s`; 414 zeros up to 700):

* `E/W` between 2.00 (one zero pair in the window) and 3.70 (about 10 zeros, `s = 0.25`, `T = 300`), rising with local density.
* `Q/W` between 0.50 and 7.97 for positive windows; **`-0.52` to `-0.61` for windows built to have zero flux**
  (`ghat = G_T - lambda G_T'`, `sum c = 0`, `Q = -E/4 < 0` while `W > 0`). No constant.
* **No proportionality, structurally**: under RH the diagonal of `Q` is `0` (`margin_single` at `a = 1/4`) and the diagonal
  of `W` is `1`. `Q = lambda W` on all states would force `lambda = 0`, contradicting `margin_pair_neg`.
  `Q + C W >= 0` needs `C >= 1/4 lambda_max(Gram)`, which grows like `log gamma`: no uniform constant.

The explicit formula for the scattering coefficient (Lean, `Re s > 1`, exact and absolutely convergent):

**`logDeriv_phi_hasSum`**: `HasSum (fun n => Lambda n * (n - 1) / n^(2s)) ((psi(s - 1/2) - psi(s) - phi'/phi(s))/2)`,
i.e. `phi'/phi(s) = psi(s - 1/2) - psi(s) - 2 sum Lambda(n)(n-1) n^{-2s}` (the `log pi` terms cancel). Numerics section 8: formula vs
finite difference, 1.3e-10 at `s = 2` (the other two test points are limited by truncating the series at `n = 4e5`, error
`~ N^{-(2 Re s - 2)}`).
On the unitary line `Re s = 1/2` the same formula is `4 Re Lambda'/Lambda(1 + 2ir)` and lives on `Re s' = 1`
(`s' = 2s`), the edge where the prime series is conditionally convergent (PNT level, not in Mathlib); Weil's formula lives on
`Re s' = 1/2`. The two are the same contour integral on two lines; the zeros are the residues between them.
Archimedean parts, **`arch_split`** (with **`digamma_duplication`**):
`2 Re psi(1/2 + ir) - 2 log pi = archKernel(r) + archOdd(r) + 2 log 2`, where `archKernel` is the sealed Weil kernel (even
`Gamma_R(1/2 + it)`) and `archOdd(r) = Re psi(3/4 + ir/2) - log pi` is the odd sector (`Gamma_R(3/2 + it)`). The scattering phase
sees both Heisenberg kernels (BK's S-even and S-odd sectors), numerically confirmed (section 7, 1e-10).

## 4. Exact Lean statements (all in `RH.Plans.LPMargin`, namespace-qualified in the file)

* `flux_identity (w c : iota -> C) (hw : forall i, 0 < (w i).re) : 2 * (bpair w c).re = - normSq (sum i, c i)`
* `margin_eq : margin a w c = 1/2 * normSq (sum c) - a * (energy w c).re`
* `margin_single [DecidableEq iota] : margin a w (Pi.single j 1) = ((w j).re - a) / (2 * (w j).re)`; `margin_single_nonneg_iff : 0 <= margin a w (Pi.single j 1) <-> a <= (w j).re`
* `energy_pair_pos (w : Fin 2 -> C) (hw) (hne : w 0 != w 1) : 0 < (energy w ![1, -1]).re`;
  `margin_pair_neg (a) (ha : 0 < a) (w : Fin 2 -> C) (hw) (hne) : margin a w ![1, -1] < 0`
* `margin_line (delta c : iota -> R) : margin (1/4) (fun j => 1/4 + delta j * I) (fun j => c j) = 1/2 * sum i, sum j, c i * c j * (4 (delta i - delta j)^2 / (1 + 4 (delta i - delta j)^2))`
* `energy_eq_integral (w c) (hw) : energy w c = int u in Ioi 0, ((norm (sum i, c i * exp(-conj (w i) * u)))^2 : C)`
* `logDeriv_phi {s} (hs : 1 < s.re) : logDeriv phi s = digamma (s - 1/2) - digamma s - 2 * (LSeries Lambda (2s - 1) - LSeries Lambda (2s))`;
  `logDeriv_phi_hasSum` as above. `phi s := completedRiemannZeta (2s-1) / completedRiemannZeta (2s)` (same as `Scattering.lean`).
* `digamma_duplication (hz : 0 < z.re) : digamma (2z) = digamma z / 2 + digamma (z + 1/2) / 2 + log 2`
* `arch_split (r : R) : 2 * (digamma (1/2 + r I)).re - 2 * log pi = RH.Thesis.archKernel r + archOdd r + 2 * log 2`
* Helpers: `hasDerivAt_Gammaℝ` (copied from `BKHeisenberg`), `logDeriv_Lambda`, `Lambda_eq`, `kpair_re`, `pair_ineq`.

## 5. Verdict

**"Q is genuinely different from W", but different in a sterile way: it carries no positivity the Weil form lacks.**

* Not W in disguise: the margin form has no diagonal and the Weil form is the diagonal; they are different functionals of
  the same explicit-formula trace `W_g` (Abel mean vs Bohr mean), related by the zero pair-correlation operator, and neither
  dominates the other with a uniform constant.
* Not a positivity statement: `Q_a` is indefinite for every `a > 0`, RH or not. The strong decay `||Z(t)|| <= M e^{-t/4}` is
  false (the spectral projections `kappa_j` are unbounded). The only true form is the family of Lyapunov weights `P_a`,
  `a < 1/4`, whose positivity is the free positivity of an energy and whose content is convergence of
  `int e^{2as}|y(s)|^2 ds`.
* What the physics does supply: the cusp output at depth `t` is `y(t) = e^{-t/4} W_g(t/2)`, i.e. the explicit-formula trace at
  prime scale `x = e^{t/2}`, smoothed. Energy conservation gives `W_g in L^2(e^{-u} du)` unconditionally; that is
  the trivial region `Re rho <= 1` (`resonance_re_le_half_of_LP`). The sharp statement `y(t) e^{t/4}` subexponential for
  all windows is `W_g(u) = O(e^{eps u})`, i.e. `psi(x) - x = O(x^{1/2+eps})`: **von Koch (1901)**. So the "cusp outflow +
  Heisenberg" reading is: Heisenberg (arch kernel, even + odd) is the smooth part of `W_g`, the primes are the oscillating
  part, and the LP decay rate is the size of the oscillation. That is a faithful physical picture of the wall, not a way over it.
* I do not expect a form inequality derived from this picture to add anything to `W >= 0`: it would have to be a bound on
  the pair-correlation operator of the zeros, and Montgomery's pair-correlation theorem covers only `|alpha| < 1` (under RH).

Not undetermined: the three questions "same form?" (no), "positive form?" (no, indefinite), "new mechanism?" (no, equals
von Koch) are each decided above. What is NOT established: the model identification `K = H^2 (-) Theta H^2` (classical but
not formalised; the Lean theorems hold for any resonance data `w_j` with `Re > 0` and do not need it), eventual compactness
used for `omega_0 = s(B)`, and the growth `kappa_j -> infinity` is a paper argument (Weyl bound) with numerics showing only
the trend.

## 6. Left, and suggested ledger entry

* Left: prove `kappa_j` formula (`Theta'(w_j) = 2 Lambda'(rho)/Lambda(rho+1) * b(w_j)`) in Lean (needs derivative of
  `completedRiemannZeta` at a zero; routine); the mean-ergodic bound `kappa_j <= M` (finite-dimensional: projection as a
  Cesaro mean of unimodular-twisted `C(t)`); the Bohr-mean identity `W = lim (1/S) int_0^S W_g^2`; `phi'/phi` on the line.
* Suggested `LIVE_PROOF.md` section 8 negative (not written there; that file is outside this folder):
  "2026-11-02 LP margin: `Q = -Re<Bf,f> - 1/4||f||^2` is indefinite (cusp flux is rank one: `margin_pair_neg`); the
  strong decay `||Z(t)|| <= M e^{-t/4}` is false (`kappa_j >> gamma^{1/3}`); the Lyapunov-repaired margin is RH <=> von Koch;
  the Weil form is the Bohr-mean diagonal of the explicit-formula trace, LP energy its Abel mean (differ by zero
  pair-correlation); no new positivity. Lean: `intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean`."
