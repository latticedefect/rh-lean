# Golden horizon-relative radial kernel

Date: 2026-09-12

## Result

The viable inter-level coordinate is not the absolute tooth position
`log n`.  It is the distance of every lower shell from the terminal golden
horizon:

\[
u_{P,n}=\log(P/n),\qquad 1\le n<P.
\]

Pull the positive-half-line Pólya kernel

\[
k(u)=\frac{e^{-u/2}}{1-e^{-2u}}
     =\sum_{j\ge0}e^{-(2j+1/2)u}
\]

back along `n/P=e^{-u}`.  The resulting exact finite weight is

\[
\boxed{
\omega_{P,n}
=\frac{\Lambda(n)}{n}k(\log(P/n))
=\frac{\Lambda(n)}{\sqrt{nP}\,[1-(n/P)^2]}.}
\]

Thus the lower-shell radial form is

\[
\mathcal R_{P}(f)
=\sum_{1\le n<P}\omega_{P,n}
  J_f(\log(P/n)),
\qquad
J_f(u)=\operatorname{weightedJump}(\Phi,f,u).
\]

Every term is nonnegative.  This is the literal mathematical version of
"all `Q` walking up to `P`": the same arithmetic shell is read by its distance
from the current endpoint, so mass near the endpoint stays at finite radial
distance as `P` grows.  It avoids the fatal super-exponential tail in the
same-level Petersson attempt, where each tooth remained fixed at `log n`.

This does **not** prove RH.  It constructs and verifies the radial/archimedean
leg that the endpoint involution must still couple to the photon variance.

## Why the prime number theorem supplies the continuum

At height `w=log P`, the already formalized moving von-Mangoldt sum is

\[
e^{-w/2}\sum_n \Lambda(n)e^{-\log n/2}F(w-\log n)
=\sum_n\frac{\Lambda(n)}{\sqrt{nP}}F(\log(P/n)).
\]

Choose

\[
F(u)=\chi(u)\frac{J_f(u)}{1-e^{-2u}}.
\]

Then the summand is exactly `chi(u) * omega_(P,n) * J_f(u)`, while the PNT
limit is

\[
\int e^{-u/2}F(u)\,du
=\int\chi(u)k(u)J_f(u)\,du.
\]

No Deligne bound and no local-circle assertion enters this bridge.  The
arithmetic input is the quantitative prime number theorem already used by
`PolyaMovingPrime`.

For the literal lower packing, take a one-sided taper with `chi(u)=0` for
`u<=0`.  Lean then proves that every `n>=P` term in the symmetric moving sum
vanishes, leaving only `n<P`.  A practical smooth exhaustion should vanish on
`[0,epsilon]`, equal one on the interior, and vanish again beyond `R`; the
remaining analytic bookkeeping is `epsilon -> 0` and `R -> infinity`.

## What is now verified in Lean

The module is
`lean_rh_final/RHClose/GoldenHorizonRelativeKernel.lean`.

- The coordinate, radial weight, lower-shell form and finite total energy are
  defined at lines 44-98.
- `exp_neg_horizonDistance`, `exp_neg_two_horizonDistance`,
  `exp_neg_half_horizonDistance`, and `candidateKernel_horizonDistance` prove
  the exact pullback identities at lines 100-144.
- `candidateKernel_eq_tsum` identifies the closed kernel with the half-integer
  Lévy series at lines 164-186.
- Positivity of each radial term, the lower-shell sum, and the prime-plus-radial
  total is proved at lines 188-231.
- `movingShellSummand_eq_taperedHorizonTerm` proves equality of every moving
  PNT summand with its horizon-relative packing term at lines 233-281.
- `compactHorizonRadialEnergy_log_eq_packing` identifies the complete compact
  moving sum at `w=log P` with the finite packing at lines 283-297.
- `compactHorizonPackingEnergy_eq_lower_of_nonpos_zero` proves that a one-sided
  taper leaves literally only `Q<P` at lines 299-323.
- `compactHorizonRadialEnergy_tendsto_taperedArch` reuses the existing PNT
  theorem to obtain the compact archimedean limit at lines 360-385.
- `compactLowerHorizonPackingEnergy_tendsto_of_natCofinal` carries that result
  to every cofinal natural endpoint sequence at lines 444-464.
- `compactGoldenPackingTotalEnergy_tendsto_of_natCofinal` adds the already
  verified full prime diagonal and proves convergence to prime energy plus
  compact archimedean energy at lines 466-488.
- `compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily` plugs the same
  statement directly into the `GoldenPrimeWaveFamily.levelPrime` sequence
  used by the existing RH consumer at lines 490-513.  It is conditional on a
  supplied family and cofinal rung; it does not construct them.
- `integral_candidateKernel_weightedJump_eq_fullWeightedLevyEnergy` proves by
  Tonelli that the untapered positive-half-line kernel integral is exactly the
  existing `fullWeightedLevyEnergy` at lines 515-561.

The selected module compiles.  All printed declarations at lines 563-588 have
only `propext`, `Classical.choice`, and `Quot.sound`; none has `sorryAx`.
Warnings about legacy `sorry` declarations elsewhere in the transitive build
are not dependencies of these printed declarations.

## Numerical probe

The exploratory script
`sage/golden_horizon_relative_kernel_2026_09_12.py` evaluates the literal
prime-power weights for the diagnostic inert-prime endpoints
`167, 1013, 5003, 20023, 100003`.  Its machine-readable output is
`sage/_out/golden_horizon_relative_kernel_2026_09_12.json`.

Ratios of the radial sum to the truncated target integral were:

| window `(radius, frequency)` | 167 | 1013 | 5003 | 20023 | 100003 |
|---|---:|---:|---:|---:|---:|
| `(0.35, 0)` | 0.977859 | 0.989844 | 1.000544 | 0.999824 | 1.000512 |
| `(0.70, 0)` | 0.990782 | 0.995654 | 1.000251 | 1.000017 | 1.000187 |
| `(1.40, 0)` | 0.990174 | 0.995380 | 1.000301 | 1.000023 | 1.000199 |
| `(1.40, 12)` | 0.946130 | 0.980722 | 0.997553 | 0.996841 | 1.002183 |

This is floating-point evidence only: eight terms of the numerical `Phi`
series, `u<=5`, and no certified truncation error.  The Lean PNT theorem, not
this table, is the rigorous convergence result under its displayed compact
profile hypotheses.  The listed endpoints are a diagnostic inert-prime
sequence, not a proof that every one carries the required golden orbit.

## Exact proof boundary and next theorem

The finite candidate total energy is now fixed:

\[
\mathcal T_{P,\chi}(f)
=\mathcal D_{\mathrm{prime},P}(f)
 +\mathcal R_{P,\chi}(f)\ge0.
\]

Along any cofinal golden endpoint sequence, Lean proves its compact-taper
limit

\[
\mathcal T_{P,\chi}(f)\longrightarrow
\mathcal D_{\mathrm{prime}}(f)
+\int\chi(u)k(u)J_f(u)\,du.
\]

After the one-sided taper is exhausted this target is the full Pólya energy
`D_Phi(f)`.  Positivity of `T_(P,chi)` alone is not the RH gap; it only gives a
nonnegative energy already visible analytically.

The remaining novel theorem has to come from the **complete packing Born
square and endpoint involution**, not from another scalar adapter:

\[
\boxed{
\mathcal T_{P,\chi}(f)
=\frac18\operatorname{Var}_{P,\chi}(f)
 +\|A_{P,\chi}f\|^2,
\qquad
\operatorname{Var}_{P,\chi}(f)\to\operatorname{Var}_\nu(f).}
\]

The endpoint-reflection part of this obligation has now been sharpened in
`GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md`.  The exact law
$k(-u)=-e^{-u}k(u)$ produces normalized orientation shares whose difference
is $\tanh(u/2)$ and whose complementary coefficient is
$\operatorname{sech}^2(u/2)$.  Lean also proves the complete all-`Q^e<P`
endpoint-interference split after summing the Hecke wave, so its cross-prime
terms are retained.  What remains is to identify that complete oriented norm
with $\mathcal T_{P,\chi}$ and its coherent endpoint-odd norm with the finite
window variance; the algebraic extraction of `1/8` alone is not the gap.

The arithmetic/spatial supplier must still construct the actual cofinal
packing actions and intertwiner

\[
\mathcal I_P K_{P,n}=T_n(P)\mathcal I_P
\]

for all prime powers `n<=P`, and it must derive the horizon coefficient from
that geometry rather than insert it.  The golden endpoint involution then has
to organize the prime/radial cross terms into the `1/8` photon channel plus a
nonnegative complement.  Proving that decomposition, the taper regularity
and exhaustion, and the microscopic Kerr realization would feed the existing
RH-equivalent consumer.  None is asserted here.

The conceptual advance is precise: the missing archimedean continuum is no
longer an unspecified extra Hilbert space.  It is the scaling limit of the
same von-Mangoldt `Q` shells measured relative to the moving endpoint `P`.
