# The horn route: (2,3,n) spectral triples dissolving into PSL2(Z) (2026-11-03)

Tom: "this will work in lean ... trust me"; "seems like a good overlap with connes spectral triple". Lean: `Horn.lean` (this folder; intake, not built;
checked with lean-lsp only, no `lake build`). Imports `Mathlib` and the sealed hub (`Theorems.Thm_RH_Hub_leaf_iff_photonFree`, `..._leaf_iff_mathlibRH`).
`lean_verify` on `rh_of_hornLimit`, `pileup_lower_bound`, `horn_regularised_zeta`, `prime_sum_squares`: `propext, Classical.choice, Quot.sound`.
No `sorry`/axiom/`native_decide`/`partial def`/`#eval`. Part S is a verbatim copy of `triangle_geometric/Scattering.lean` (lines 8-244). Namespace `RH.Plans.Horn`.
Conventions (Selberg normalisation, `g(u) = (1/2pi) int h cos(ru)`, `cont_density_split`) are those of `../triangle_family/NOTES.md`, not re-checked against the books.

## 1. Connes dictionary

| Connes | Horn.lean / the repo |
|---|---|
| spectral triple `(C(X_n), L2(X_n), D_n = sqrt(Delta_n))`, compact resolvent, `D_n^2 >= 0` | `SpectralTriple` (`lam`, `lam_nonneg`, `lam_tendsto`; `dEig = sqrt lam`, `dEig_sq`); Selberg `lam_j = 1/4 + r_j^2`, `r_j` real or in `i[-1/2,1/2]`: `selberg_param` |
| trace pairing `h |-> Tr h(D)` | `SpectralTriple.trace H = sum_j H(r_j^2)` (test functions `h_H(r) = H(r^2)`: even, no complex continuation needed); positive-definite `pd g (r^2) = (int g cos(rw))^2` (`hOf_pd`) |
| positivity of the triple | `trace_nonneg` (any `H >= 0` on `s >= -1/4`), `trace_pd_nonneg` (squares: needs only real spectrum) |
| the limit: continuous spectrum, Connes' absorption picture | `PSL2(Z)`: `Dc.disc` + `Dc.cont`, `ContIsScattering` (`(1/4pi) int h (-phi'/phi)(1/2+ir)`) |
| trace formula = Weil's explicit formula | Selberg trace formula `TraceData.Trace` for each `X_n` and for `PSL2(Z)`; Weil side in the repo: `weilForm x g = archPart g - <g, P_x g>` (`Companion.weilForm_eq_arch_sub_lefschetz`), `ConnesRZ.weilDistribution (g * g~) = weilForm x g` (`FillM3M7.weilDistribution_conv_window`) |
| absorption spectrum = zeros (cokernel) | `BerryKeating_Theta`: `Lambda(s) = (2/2^{1/4}) Mellin(P - 2^{1/4}/(2u))(s)` on `0 < Re s < 1` (`completedRiemannZeta_eq_mellin_periodizedReg`, `hasMellin_periodizedReg`); the horn's `phi(s) = Lambda(2s-1)/Lambda(2s)` is built from the same `Lambda` |
| semilocal positivity (Connes-Consani Thm 1) | the repo's base case `photonFree_le_two` (photon-free positivity at every level `1 < x <= 2`); the horn does not touch it |

Not formalised: that the Selberg `disc` is `Tr` of the actual Laplacian of `Delta(2,3,n)` (`TraceData.IsSpectrum` is a hypothesis), that `TraceData` is the
data of the orbifold, any identification of `Hyp_n` with a length spectrum (`hyp` is a bare functional; `TriangleFamily.HyperbolicData` carries the spec).

## 2. The statements

* `TraceData` (`K, disc, cont, hyp, par`), `Trace adm D` (Selberg trace formula, a Prop), `IsCompact`, `IsSpectrum adm D T` (`D.disc (h_H) = T.trace H`), `GeomIntegrable`.
* `muN` (the dissolving measure): `mu_n(h) = Sum_j h(r_j^(n)) - int h (K_n - K_inf) + Par_inf(h)`, i.e. the eigenvalue measure minus the Weyl and elliptic terms of `X_n`
  relative to `PSL2(Z)` (the order-n corner is the one that becomes the cusp), plus the cusp's parabolic term.
* **`HornLimit adm Dn Dc`**: `mu_n(h) -> Dc.disc h + Dc.cont h` for admissible `h` (the limit's discrete + continuous measure). Named analytic input.
* **`muN_eq`** (exact, from the two trace formulas): `mu_n = Dc.disc + Dc.cont + (Hyp_n - Hyp_inf)`. **`hornLimit_iff_hypConverges`**: `HornLimit` <=> `Hyp_n(h) - Hyp_inf(h) -> 0`
  (the closed-geodesic terms converge). So the horn is exactly the statement that the length spectra of `Delta(2,3,n)` converge weakly to that of `PSL2(Z)`.
* `GeomLimit`: `int h (K_n - K_inf) - g0(h) log n -> int h ellDensity`, `ellDensity = -(Re psi(1/2+ir) + log 2pi)/(2pi)`. Statement identical to the proved
  `TriangleFamily.nh_geometric_limit` (any `(p,q)`); here a Prop (the 1400-line proof is not copied).
* `reg_limit`: `HornLimit` + `GeomLimit` => `Sum_j h(r_j^(n)) - g0(h) log n -> disc_inf + cont_inf - par_inf + int h ellDensity =: limitPairing`.
* `cont_scattering_integrated` (integrated `cont_density_split`), `gamma_cancel` (Gamma-part + `ellDensity` = `-(1/2pi) log(2pi^2)`), `limitPairing_eq_zeta`,
  **`horn_regularised_zeta`**: with `ContIsScattering`, `AdmOK`:

      Sum_j h(r_j^(n)) - g0(h) log n  ->  Sum_j h(r_j^inf) - g0(h) log(2 pi^2) - Par_inf(h) + zetaPart(h),     zetaPart(h) = (1/pi) int h Re zeta'/zeta(1+2ir) dr.

  The Gamma factors cancel completely; the only arithmetic left is `zetaPart`, a form **on the line Re = 1 of zeta**.

## 3. What positivity gives (the honest part)

* Each triple is positive: `disc_nonneg` (`D.disc (h_H) >= 0` for `PosTest`: admissible and `H >= 0` on `s >= -1/4`).
* **`pileup_lower_bound`**: `HornLimit`, `GeomLimit`, positive triples => for positive `H` and every `eps > 0`, eventually `-(log n) g0(h) < limitPairing + eps`.
* **`pileup_vacuous`**: if `g0(h) > 0`, then for *every* real `c`, eventually `-(log n) g0(h) < c`. So that is no constraint on the limit at all. `g0_pos`: every
  non-zero, continuous, non-negative, integrable `h` has `g0(h) > 0`. Conclusion: the positivity of the compact Laplacians is absorbed by the pile-up
  `g0 log n` (the dissolving eigenvalues, density `log n / 2pi`); the regularised limit (a limit of positive numbers minus a diverging positive term) carries no sign.
  Only `g0(h) = 0` would descend, and a positive `h` with `g0(h) = 0` is `0`.
* `HornPositivity adm Dc`: `limitPairing >= 0` on positive test functions. This is the conclusion the route would need; it is **not** implied by `HornLimit` (named Prop `PositivityDescends`, gap 1).
* **`hornPositivity_iff_zeta_form`**: given `ContIsScattering`, `AdmOK`, `HornPositivity` <=> for all positive `H`,
  `g0(h) log(2pi^2) + Par_inf(h) <= Sum_j h(r_j^inf) + zetaPart(h)`. A one-sided inequality for a form on `Re s = 1`.
* The limit *measure* (discrete + continuous) is not a positive measure: the continuous density `-(1/4pi) Re phi'/phi(1/2+ir)` is negative near `r = 0` (hand estimate, unreceipted),
  and for `PSL2(Z)` itself no positivity is claimed. Positivity of the limit pairing is therefore a genuine extra claim, true or false unknown here.

## 4. Is it photon-free Weil positivity? No: a different form (exactly how)

`weilForm x g = archPart g - <g, P_x g>`, `P_x = sum_{n<=x} (Lambda(n)/n) heckeW n`: prime comb `Lambda(n) n^{-1/2} A_g(log n)` over **all** `n`, kernel
`k(tau) = Re psi(1/4 + i tau/2) - log pi` on the **critical line** (Lean, `RH.Thesis`). The limit pairing (`limitPairing_eq_arch_sub_lefschetz`, with `ZetaPartIsPrimeSum`) is

    limitPairing(h) = [disc_inf - g0 log(2pi^2) - Par_inf](h)  -  2 sum_m Lambda(m) m^{-1} g(2 log m),

the same shape (arch - Lefschetz), but:

1. **Line.** `digamma_line_shift`/`contDensityGamma_eq_arch`: the Gamma-part is Weil's kernel at the *complex* point `tau = 2r - i/2` (`Re s = 1`), not the real `tau`.
   Positive-definite on real `r` is positive-definite on the line `Im tau = -1/2`, a different test-function class from Weil's (positive at the zeros `tau = gamma`).
2. **Squares.** `prime_sum_squares`: `sum_n Lambda(n)/n G(2 log n) = sum_{m = n^2} Lambda(m) m^{-1/2} G(log m)` (uses `Lambda(n^2) = Lambda(n)`): Weil's prime comb restricted
   to perfect squares, i.e. the Lefschetz trace of the even Frobenius powers `F_p^{2k}` (the `zeta(2s)` Euler product), whose zeros are at `Re s = 1/4`.
3. No pole term `2 M_0^2`; instead `disc_inf`, `Par_inf`, `g0 log(2pi^2)`.

So the limit positivity is a Lax-Phillips-type positivity of the explicit-formula form for `zeta(2s')` on `Re s' = 1/2` (equivalently `zeta` on `Re = 1`), not Weil's criterion on `Re = 1/2`. Nothing in the
repo converts it into `PhotonFreePositivity`; that is `HornBridge` (gap 2). `rh_of_hornLimit : HornLimit -> PositivityDescends -> HornBridge -> RiemannHypothesis` is only the composition through
`RH.Hub.leaf_iff_photonFree` and `leaf_iff_mathlibRH`. Not proved that gap 2 is false either.

## 5. Open / not claimed

`Trace`, `IsCompact`, `IsSpectrum`, `GeomIntegrable`, `GeomLimit` (proved in TriangleFamily, not copied), `HornLimit`, `ContIsScattering`, `AdmOK`
(`integrable_h_reDigammaHalf` is a TriangleFamily theorem; ζ-density integrability is classical, not proved), `ZetaPartIsPrimeSum`, `PositivityDescends`, `HornBridge`,
`HornPositivity`. No existence of the family `X_n` as Laplacian spectra, no convergence theorem for spectra under cone-to-cusp degeneration, no Fourier-inversion identification `gFun (pd g) = A_g`.
