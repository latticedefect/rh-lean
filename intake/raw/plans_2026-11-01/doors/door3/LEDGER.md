# Door 3 LEDGER: real-rooted / Lee-Yang convergence to Xi, and the Banach approximants (2026-11-01)

Files (this folder):
* `Door3.lean` : sealed imports only, checked through the shared LSP and `lake env lean`. 2 `sorry`.
* `Door3Gas.lean` : the Lee-Yang spine (coupled primon gas). Imports the compiled intake `Plans.Nov01.Ruelle.*`
  (so it is NOT visible to the LSP). Compile with
  `lake env sh -c 'LEAN_PATH=$LEAN_PATH:/Users/tomblackburn/Developer/rh-lean/.lake/ruelle/build lean intake/raw/plans_2026-11-01/doors/door3/Door3Gas.lean'`
  (about 5 s). 1 `sorry` (the core).
* `B_scratch.lean`, `Gas_scratch.lean` : development scratch (LSP-friendly, `import Mathlib`), same content as the filled parts.

No `lake build`, nothing installed, nothing outside this folder written. Door3Gas uses `lake env sh -c "LEAN_PATH=..."` exactly as the
ruelle folder's own `c.sh` does.

## Verdict in one line
Every convergence hypothesis of the door is **equivalent to RH** (shown in Lean for the real-zero door and for the coupled-gas
door); the content is in the choice of approximants and (for the gas) of the gauge. What the pass adds is (a) the analytic half of the
de Bruijn-Newman chain, proved, and (b) a Lean-checked **gauge law** that says what any coupled-primon-gas witness must look like,
and kills every scalar normalisation and (by hand) every Gamma-times-rational one. No sorry here is a fill candidate.

## Shape
```
RiemannHypothesis
 <- [Door3Gas] rh_of_coupledPrimonLimit : CoupledPrimonLimit -> RH           PROVED (ruelle_core per volume + sealed Hurwitz)
      rh_iff_coupledPrimonLimit : RH <-> CoupledPrimonLimit                  PROVED (unrestricted gauge: take c = xi, n k = 0)
      coupledPrimonLimit_core : CoupledPrimonLimit                           SORRY  (RH-strength, = RH by the line above)
      no_scalar_gauge, gauge_law, gauge_law_sharp                            PROVED (the obstruction, below)
 <- [Door3] rh_of_realRooted_approximants (copy of RealZeroDoor; sealed Hurwitz)            PROVED
      rh_of_realRooted_times : t_k -> 0, H(t_k) real-rooted -> RH                          PROVED from H_zero
        H_differentiable (B1), H_jointContinuous (B2), tendstoLocallyUniformly_H           PROVED  (new, ~250 lines)
        H_zero (B3) : H 0 z = (1/4) Xi z                                                   SORRY   (Polya 1926, standard)
      door3_deBruijnNewman : RH from realRooted_near_zero (B4)                             PROVED from B4
        realRooted_near_zero (B4) : real-rooted times accumulate at 0  (= Lambda <= 0)     SORRY   (RH-strength)
 <- [Door3] rh_of_leeYangFamilyConverges : LeeYangFamilyConverges -> RH (abstract LY family)   PROVED
 <- [Door3] rh_of_gram_banach_approx : Gram-form approximants (positivity free) + contraction -> RH   PROVED
```
`#print axioms` (scratch copies, printed, not left in the files):
```
Door3:  rh_of_realRooted_approximants / H_differentiable / H_jointContinuous / tendstoLocallyUniformly_H /
        rh_of_leeYangFamilyConverges / rh_of_gram_banach_approx : [propext, Classical.choice, Quot.sound]
        rh_of_realRooted_times / door3_deBruijnNewman           : [propext, sorryAx, Classical.choice, Quot.sound]
Door3Gas: rh_of_coupledPrimonLimit / rh_iff_coupledPrimonLimit / no_scalar_gauge / gauge_law_sharp / primonZ_real_ray' :
        [propext, Classical.choice, Quot.sound]
        door3_leeYang_spine : depends on sorryAx through coupledPrimonLimit_core only
```

## Filled
| name | file | statement |
|---|---|---|
| `rh_of_realRooted_approximants`, `_smul` | Door3 | entire real-rooted `F k -> c Xi` locally uniformly => RH (sealed Hurwitz, `t = -i(s-1/2)`) |
| `Phi_bound` | scratch/Door3 | `|Phi u| <= C exp(9u/2 - pi e^{2u})` for `u >= 0` (from `n^2 e^{2u} >= e^{2u} + n - 1`, summable `n^4 e^{-pi n}`) |
| `integrableOn_gauss_dexp` | Door3 | `exp(A u^2 + L u - pi e^{2u})` integrable on `(0,inf)` (`poly_le_exp_two_mul`, thesis lemma, + `integrable_of_isBigO_exp_neg`) |
| `H_differentiable` (B1) | Door3 | `Differentiable C (H t)`, `H t z = int_{u>0} e^{t u^2} Phi(u) cos(z u) du` (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) |
| `H_jointContinuous` (B2) | Door3 | `(t,z) |-> H t z` continuous (`continuousAt_of_dominated`) |
| `tendstoLocallyUniformly_H` | Door3 | `t_k -> 0 => H(t_k) -> H 0` locally uniformly (Heine-Cantor, `Continuous.tendstoUniformly`) |
| `rh_of_realRooted_times` | Door3 | `t_k -> 0`, each `H(t_k)` real-rooted => RH (uses B3) |
| `door3_deBruijnNewman` | Door3 | RH from `realRooted_near_zero` |
| `zeros_on_circle`, `realZeros_of_leeYang`, `rh_of_leeYang_approximants` | Door3 | copy of RealZeroDoor Lee-Yang face |
| `rh_of_leeYangFamilyConverges` | Door3 | the abstract Lee-Yang family hypothesis `LeeYangFamilyConverges` => RH |
| `rh_of_gram_banach_approx` | Door3 | `Q n k g = sum_i (L n k i g)^2` makes `hpos` of the sealed Banach route free; only the contraction `hbanach` remains |
| `norm_isingZ_sub_one_le` | Door3Gas | `‖isingZ n J beta z - 1‖ <= prod(1 + ‖z_i‖) - 1` for ANY `J >= 0`, `beta > 0` (weights `exp(-2 beta cut) in (0,1]`, `w_empty = 1`) |
| `one_le_isingZ_of_nonneg` | Door3Gas | real nonnegative fugacities => `isingZ` is real and `>= 1` |
| `sum_fug_le`, `sum_fug_le'`, `primonZ_real_ray`, `primonZ_real_ray'` | Door3Gas | for distinct integer bases `q_i >= 2` and real `sigma >= 4`: `1 <= ‖primonZ‖ <= exp(K)` and sharper `<= exp(2^(4-sigma) K)`, `K = sum_{m} m^(-7/2)` |
| `rh_of_coupledPrimonLimit` | Door3Gas | the composition Tom asked for |
| `rh_iff_coupledPrimonLimit` | Door3Gas | the core hypothesis with an unrestricted gauge IS RH |
| `no_scalar_gauge` | Door3Gas | **NEG** no ferromagnetic prime-site gas, any couplings, any `beta`, any prime/integer sites, any scalars `c_k` converges to xi |
| `gauge_law`, `gauge_law_sharp` | Door3Gas | **NEG-structure** if `c * Z_k -> xi` for a fixed gauge `c`, then for real `sigma >= 4`: `‖c sigma‖ <= ‖xi sigma‖ <= exp(K 2^(4-sigma)) ‖c sigma‖` |

## Open sorries (exact Lean)
1. **B4, RH-strength, true iff RH.**
   `theorem realRooted_near_zero : forall e : R, 0 < e -> exists t : R, 0 <= t /\ t < e /\ RealRooted t` (`Door3.lean`).
   `RealRooted t := forall z, H t z = 0 -> z.im = 0`. This is `Lambda <= 0` in the de Bruijn-Newman sense (thesis normalisation, so the
   classical constant is 4 times it). With Newman's monotonicity (real-rooted at `t` => real-rooted at every `t' >= t`) it is equivalent to
   `forall t > 0, RealRooted t`, and with Rodgers-Tao (`Lambda >= 0`) it is `Lambda = 0` = RH. The easy direction is RH => B4 (Newman). Known
   unconditionally: real-rooted for `t >= 1/8` (de Bruijn 1950 in the thesis normalisation; thesis `DeBruijnStrip.deBruijnLargeTime_sharp`, whose import
   closure carries an axiom, so not ported). No weaker sufficient condition is known to me. Not attackable.
2. **B3, analytic-standard, believed true.**
   `theorem H_zero (z : C) : H 0 z = (1/4 : C) * xiLine z` (`Door3.lean`, `xiLine z = xi (1/2 + z I)`).
   Pólya 1926. Thesis: `H_zero_eq_XiLine` from `PolyaTransform : mellinWindow Phi rho = (1/2) xi rho`, proved there as `polyaTransform_holds` in a
   closure of about 7 files (PolyaKernel, PolyaKernelSchwartz, PolyaTransform). Hand check of the Mellin computation (not Lean): termwise
   `int e^{(s-1/2)u} (2 pi^2 n^4 e^{9u/2} - 3 pi n^2 e^{5u/2}) e^{-pi n^2 e^{2u}} du = pi^{-s/2} n^{-s} [Gamma(2+s/2) - (3/2) Gamma(1+s/2)]`
   and `[...] = Gamma(s/2) (s/2)(s-1)/2`, giving `Lambda(s) s(s-1)/4 = xi(s)/2` for `Re s > 1`. The two hard steps are (i) Phi even (Jacobi theta
   functional equation; needed to pass from `int_{u>0}` to `int_R`) and (ii) analytic continuation from `Re s > 1` (identity theorem; needs
   two-sided decay of Phi). Estimated 300 to 600 lines; I did not start it (parked, budget), but it is not RH-strength and is the one non-RH
   sorry in the chain. An alternative route avoiding evenness would use `completedRiemannZeta` as a Mellin transform on `(1, inf)` from Mathlib's
   `hurwitzEvenFEPair` machinery; not tried.
3. **`coupledPrimonLimit_core : CoupledPrimonLimit`** (`Door3Gas.lean`). RH-strength, equal to RH by `rh_iff_coupledPrimonLimit`.
   ```lean
   def CoupledPrimonLimit : Prop :=
     exists (c : C -> C) (n : N -> N) (J : forall k, Fin (n k) -> Fin (n k) -> R) (beta : N -> R) (q : forall k, Fin (n k) -> N),
       IsGauge c /\ (forall k, 0 < beta k) /\ (forall k i j, 0 <= J k i j) /\ (forall k i j, J k i j = J k j i) /\
       (forall k i, (q k i).Prime) /\ (forall k, Function.Injective (q k)) /\
       TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (beta k) (fun i => (q k i : R)) s) xi atTop {s | 1/2 < s.re}
   ```
   `IsGauge c := AnalyticOnNhd C c strip /\ forall s in strip, c s != 0`. The gauge is the whole escape and the whole content (next section).
   Unproved, not attackable as stated: it is satisfied only by gauges that already encode xi's zero-freeness.
4. `LeeYangFamilyConverges` (`Door3.lean`) and `XiIsLeeYangLimit` (ruelle folder) are definitions, not sorries: hypotheses of
   `rh_of_leeYangFamilyConverges` / `rh_of_xiIsLeeYangLimit`. Both are RH-strength and strictly stronger than RH (RH does not give a Lee-Yang
   approximation; thesis `TypedDoorUnsatisfiable` refutes the uncentered typed version, the centered one is Newman's condition on Phi).
5. Banach: no sorry; hypothesis `hbanach` of `rh_of_gram_banach_approx`: for each `n >= 2`, `g` a level-`(n+1)` photon-free window, some `kappa < 1`
   with `|Q n (k+1) g - weilForm n g| <= kappa |Q n k g - weilForm n g|` for `Q n k g = sum_i (L n k i g)^2`. RH-strength (constant `Q = weilForm`
   is admissible, with `hpos` the claim itself). See "Banach" below.

## The obstruction analysis Tom asked for (the stages no-go, extended to ALL coupled systems)
Setting: sites `i` carry integer bases `q_i >= 2` (primes), fugacities `z_i(s) = q_i^(1/2 - s)` (`|z_i| < 1` exactly on the strip), any real symmetric
`J >= 0`, any `beta > 0`; `Z(s) = sum_S exp(-2 beta cut(S)) prod_{i in S} z_i(s)` (`isingZ`). Facts (all proved in Lean, Door3Gas):
* `w_empty = 1` and `0 < w_S <= 1`, hence `‖Z - 1‖ <= prod(1+‖z_i‖) - 1` for **every** coupling (`norm_isingZ_sub_one_le`);
* on the real ray `sigma >= 4`, `z_i(sigma) > 0`, hence `1 <= Z(sigma) <= exp(sum_i q_i^(1/2-sigma)) <= exp(2^(4-sigma) K)`, `K = sum_m m^(-7/2)`,
  uniformly in the volume (distinct bases) and in `J, beta`.
So the coupling can neither make the ray large (as the free `prod heckePoly^{-1}` bound of `NoGoXi` did) nor small: **the coupled Z is within a factor
`1 + O(2^-sigma)` of 1 on the ray, whatever the couplings.**

Consequences:
* `no_scalar_gauge` (PROVED, strictly stronger than `stages_not_tendsto_xi`): no sequence of such gases times arbitrary constants `c_k` converges to xi
  (`‖c_k‖ <= M` from sigma = 4, then `‖xi(sigma)‖ <= M e^K` for all sigma >= 4, contradicting `xi(2m) >= m!/pi^m`). Also covers `k`-dependent
  couplings, `beta -> infinity`, subsets of primes, any distinct integer bases.
* `gauge_law_sharp` (PROVED): for a fixed gauge `c`, the limit forces `‖c sigma‖ <= ‖xi sigma‖ <= exp(K 2^(4-sigma)) ‖c sigma‖` for all real `sigma >= 4`.
  So the gauge **is** xi on the ray up to a factor `1 + O(2^-sigma)`; the Gamma growth of xi cannot be left to Z.
* By hand (NOT formalised; sketch below) no gauge `c(s) = Gamma_R(s) P(s)/Q(s)` (real polynomials) works, because that would give
  `xi/c = s(s-1) zeta(s) Q/(2P)` exponentially close to 1 on the ray, hence `s(s-1) Q = 2P` as polynomials (a real polynomial tending to 0 is 0), hence
  `c(1) = 0`, but `1` is in the strip and a gauge is zero-free there. The same argument excludes `Gamma_R(s) * rational * exp(a s)` after taking logs
  (not done). So Gamma-factor normalisations are impossible: the pole of zeta at 1 (the zero of `s(s-1)` in the strip) is exactly what a Lee-Yang gas
  with an N-independent gauge cannot produce.
* Where it is escaped: only by `k`-dependent gauges (then `F_k = c_k Z_k` is just an arbitrary zero-free sequence: vacuous, equals the Hurwitz door with
  L = xi, `zeroFree_xi_limit_iff`), or by `c = xi * u` with `u` zero-free and `u = 1 + O(2^-sigma)`: `c` zero-free on the strip then says xi is, i.e. RH.
  So **no normalisation can be both explicit (built from Gamma, powers, polynomials, exponentials) and sufficient**, and the free gauge is circular.
  The free-product divergence is a second, independent obstruction: at `s = 1` the free `prod (1 + p^(-1/2))` diverges and `Z_k(sigma)` for `sigma < 3/2` is
  not bounded in k unless the coupling tames it; strong coupling (`beta -> inf`) does so but then `Z -> 1 + prod z_p -> 1` and the limit is the gauge itself.
* **Section 8 candidate (NEG, Lean, 2026-11-01, `intake/raw/plans_2026-11-01/doors/door3/Door3Gas.lean`, axioms the trio):** no sequence of ferromagnetic
  prime-site Ising partition functions `isingZ n_k J_k beta_k (q^(1/2-s))` (any `J_k >= 0` symmetric, `beta_k > 0`, distinct integer bases `>= 2`), times
  any constants `c_k`, converges locally uniformly to xi on `Re s > 1/2`; for a fixed zero-free gauge `c` the limit forces
  `‖c sigma‖ <= ‖xi sigma‖ <= exp(K 2^(4-sigma)) ‖c sigma‖` for all real `sigma >= 4`. (So: `‖c‖` must grow like xi, and `1 <= Z <= exp(K 2^(4-sigma))` on the ray.)

## Lee-Yang, de Bruijn-Newman, Banach: what each says
* **de Bruijn-Newman.** The chain is closed down to B3 and B4. B1/B2 (entire, jointly continuous) are not RH content and are proved. The whole door is
  `Lambda <= 0`. Newman's monotonicity and de Bruijn's `t >= 1/8` are true theorems but do not move B4. The Hurwitz closure is already in the door.
* **Lee-Yang.** `ruelle_core` proves the finite-volume input; the missing input is a convergence statement. Three facts constrain it:
  (a) `wZ_eq_sum`: a Lee-Yang approximant is the Fourier transform of a finite positive atomic measure with weights `exp(-2 beta cut)`; so the statement
  is "2 Phi(u) du is a weak limit, with uniform exponential tails, of ferromagnetic Ising spin-sum measures". Phi > 0 (so positivity does not obstruct).
  (b) the uncoupled sites `prod (1 - c_i z + z^2)` give trigonometric products `prod (2 cos(sigma t) - c_i)`; choosing `c_i = 2 cos(sigma gamma_i)` approximates Xi
  to any accuracy exactly when the `gamma_i` (zeros of Xi) are real: circular (RH). Choosing `c_i` from Hecke data `a_p / sqrt p` is the stage door, killed
  for xi by `stages_not_tendsto_xi`.
  (c) the s-plane gas version (`CoupledPrimonLimit`) is killed for scalars and constrained to `c ~ xi` by the gauge law.
  Verdict: no explicit family with a convergence estimate exists in the sources; I did not find one. The thesis `LeeYangRepresentation` is refuted.
* **Banach.** `hpos` is free for Gram forms (`rh_of_gram_banach_approx`, proved). The contraction is where RH sits: `Q n k g = weilForm n g` (kappa = 0) is admissible,
  and a Hecke-built `Q` cannot approximate `weilForm` of zeta because the degree-2 Hecke Euler factors give `sum_p sum_j (alpha_p^j + beta_p^j) log p p^{-js}`
  with `alpha beta = p`, whereas the Weil comb is zeta's `Lambda(n)` (degree 1) (`Composites.lean` C6). Heuristic (not proved): for the spectral
  truncation `Q n k = sum_{i <= k} (g-hat(gamma_i))^2`, the tail ratio `tail_{k+1}/tail_k -> 1` unless g-hat decays exponentially along the zeros, which compactly
  supported smooth `g` forbids on a density-`log` set only if Paley-Wiener applies along the sequence; so the geometric reading in the eigen-index is doubtful.
  The `widen_budget` receipt (NEG) says the contraction must be in the approximation index, not across levels.

## Is anything plausibly attackable?
* B3 (`H_zero`) is the only non-RH sorry, a classical identity worth 300 to 600 lines; filling it would remove the last analytic gap of the de Bruijn-Newman
  chain but would not touch RH-strength (B4).
* Everything else is RH-strength; the pass shows it cannot be weakened inside these frames: gauge law (gas), constants + monotonicity (dBN), `kappa = 0` (Banach).

## Round 2
Read `door1/LEDGER.md`, `door2/LEDGER.md` (door4 has none yet). Door 2's `evenSector_of_kreinRep` and `weilForm_fourier` give the Fourier-side positive-measure form
(`weilForm x g = (1/pi) int ghat^2 (k - 2 P_x)`), the same shape as a Lee-Yang measure statement; but both are proved RH-equivalent, so this does not give an
independent source of approximants. Door 1's `NoNegPlane`/`GhostApprox` is another RH-strength decomposition of `widen_core`; no Hecke/real-rooted content to
import. Retried B3 (looked for a Mathlib Mellin-of-theta route: none in the form needed) and B4 (no change). No new fill.

## Round 3: B3 `H_zero` filled (2026-11-01, `doors/hzero/HZero.lean`, 1290 lines, no sorry, axioms `[propext, Classical.choice, Quot.sound]`)
`RH.Door3.H_zero : H 0 z = (1/4) * xiLine z` proved by copy-and-fix from the thesis (`PolyaKernelSchwartz` evenness via `jacobiTheta_S_smul`, `PolyaTransform`
Mellin/Dirichlet for `Re rho > 1`) plus Door 3's own `H_differentiable` and the identity theorem; no forbidden axiom in the closure. Drops in for the `sorry` in
`Door3.lean` (not yet pasted there); once pasted, `realRooted_near_zero` (B4, RH-strength) is Door3.lean's only sorry. See `hzero/NOTES.md`.
