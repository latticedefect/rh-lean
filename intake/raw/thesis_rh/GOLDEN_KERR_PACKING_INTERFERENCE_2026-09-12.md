# The golden Kerr packing walk is the interference pattern

Date: 2026-09-12

## Result

Tom Blackburn's intended object is not a coefficient-indexed Hecke sum laid on
top of the geometry.  At a golden level $P$, walking the shell prime $Q$ up to
$P$ is the sequence of actions on the packed Kerr-cell modes, and the coherent
sum of those actions is the interference pattern.  The terminal shell $Q=P$
is the geometric involution.

The existing level-$167$ data now realize this statement exactly on the
axis-selected physical sector.  Let

$$
U=(\mathbf 1_8,\ x-y,\ y-z),\qquad F=\mathcal I U,
$$

where $\mathcal I$ is the cuboctahedral-face/Brandt map.  The image of $F$ is
the direct sum of the Brandt photon and the two-dimensional golden sector.  For
every required Hecke index $n=Q^e\le167$, define the unique induced packing
operator $K_n$ by

$$
T_nF=FK_n.
$$

Exact Sage arithmetic verifies this relation for all $39$ base primes
$Q\le167$ and all $52$ prime-power teeth $Q^e\le167$.  The endpoint is

$$
K_{167}=\operatorname{diag}(1,-1,-1),
$$

which is simultaneously the triangular-face antipode and the restriction of
$W_{167}=T_{167}$.  All $K_n$ commute, every good-prime Frobenius recurrence
holds after pullback, and one positive $Q$-independent Eichler metric makes all
of them self-adjoint.  These checks are implemented at
`sage/golden_kerr_packing_walk_2026_09_12.sage:123-185`.

## Why this is genuinely an interference pattern

For an endpoint-odd packing seed $\xi$, put

$$
\Psi_P=\sum_{Q^e\le P}c_{Q^e}K_{Q^e}\xi.
$$

The sum is formed before squaring.  Commutation with the endpoint gives

$$
K_P\Psi_P=-\Psi_P,
\qquad
\langle\Psi_P,K_P\Psi_P\rangle_G=-\|\Psi_P\|_G^2.
$$

The Born square is endpoint-even and its photon load is the same complete
norm.  Expanding that norm retains every pair

$$
\|\Psi_P\|_G^2
=\sum_n c_n^2\|K_n\xi\|_G^2
+2\sum_{m<n}c_mc_n\langle K_m\xi,K_n\xi\rangle_G.
$$

At $P=167$, $1{,}223$ of the $1{,}326$ off-diagonal tooth pairings are nonzero.
Thus this is not the diagonal profile or one-scalar-per-level ansatz that hit
the flatness obstruction.  The exact finite identities and the cumulative
walk through every base prime are checked at
`sage/golden_kerr_packing_walk_2026_09_12.sage:187-240`; the certified output
is `sage/_out/golden_kerr_packing_walk_2026_09_12.json` ($116/116$ checks).

The fixed $q=2$ golden identity supplies the normalization, not the whole
wave:

$$
\cos^2\theta_{\rm golden}=\frac18,
\qquad
\frac18\,\mathrm{PhotonLoad}(|\Psi_P|^2)
=-\frac18\langle\Psi_P,K_P\Psi_P\rangle_G.
$$

## Lean connection

`RHClose/KerrPackingInterference.lean` records the exact interface rather than
treating the geometry and the Hecke tower as unrelated assumptions:

- `KerrPackingHeckeRealization` requires one packing action $K_n$, one fixed
  projection $\mathcal I_P$, and
  $\mathcal I_PK_n=T_n(P)\mathcal I_P$ for every index
  (`KerrPackingInterference.lean:38-54`).
- `packingCompleteWave_odd` proves the full all-$Q^e$ packing wave is endpoint
  odd (`:86-99`).
- `project_packingCompleteWave` proves that the physical coherent wave maps
  exactly to the already-defined complete Hecke wave, with no cross term lost
  (`:101-125`).
- `packingWave_endpoint_interference` proves the negative complete-norm
  identity (`:145-161`).
- `packingWave_bornSquare_even` proves parity of the Born square
  (`:163-175`).
- `goldenPackingPhotonLoad_eq_neg_eighth_interference` connects the same
  complete interference to the golden $1/8$ (`:177-196`).

All eight printed declarations compile under Lean 4.28 with two workers and
depend only on `propext`, `Classical.choice`, and `Quot.sound`; none reports
`sorryAx`.

## Hard boundary: the packing wave cannot be prime-only

The signed-Fricke follow-up supplies a rigorous constraint on this
interpretation.  If the norm of an involuted carrier converged only to the
discrete prime energy and its signed pairing converged to
$\mathcal D_{\rm arch}-\operatorname{Var}_\nu/8$, isometry would force

$$
\left|\mathcal D_{\rm arch}(f)-\tfrac18\operatorname{Var}_\nu(f)\right|
\le \mathcal D_{\rm prime}(f)
$$

for every window.  This is impossible.  On smooth compact even windows
$f_k(w)=b(w)\cos(kw)$, the variance and prime energy remain uniformly bounded,
while $\mathcal D_{\rm arch}(f_k)\ge c\log k+O(1)$
(`FRICKE_SIGNED_COMPLETION_TEST_2026-09-12.md:101-163`).  Therefore the exact
finite $Q$-shell representation above is the discrete part of the packing
wave; it cannot by itself be the full RH carrier.

This is physically consistent with the construction rather than a refutation
of it.  A packing of Kerr horizons has both the discrete inter-cell $Q$-walk
and the radial/throat continuum.  The global interference operator must act on
both.  The canonical analytic carrier is

$$
\mathcal A f=
\left(\sqrt{k(u)}D_uf(t),
\{\sqrt{\beta_n}D_{\log n}f(t)\}_n\right),
$$

whose squared norm is the complete energy $\mathcal D_\Phi$, not merely its
prime block (`FRICKE_SIGNED_COMPLETION_TEST_2026-09-12.md:196-233`).  The common
midpoint reflection is also insufficient: it acts as $-I$ on the whole jump
carrier and produces $-\mathcal D_\Phi$, not
$-\operatorname{Var}_\nu/8$.

## Existing geometric anchors

This construction is the direct composition of facts already present in the
thesis:

- Chapter 4 defines the full Hecke profile as every $T_q$ acting at level $p$
  and assigns the $q$-axis to curvature and the $p$-axis to signature/horizon
  (`04_substrate/chapter.md:10928-10953`).
- It states that the $q=p$ endpoint collapses to the Atkin--Lehner involution
  and that each level is the spectral face of an extremal Kerr black hole
  (`:10976-10981`, `:11002-11007`).
- The triangular-face antipode and Brandt endpoint already obey
  $W\mathcal I=\mathcal IA$; the uniform face mode maps to the photon and the
  surviving odd quotient maps to the golden sector (`:5247-5261`).
- The packing cascade selects the two transverse modes $x-y,y-z$ and retains
  the Ward photon (`:5287-5307`).
- The internal checkerboard receipt proves a phase-dressed mirror at every
  triangular cell, the nontrivial link energy, the connected $72$-cell
  bipartite face graph, and global reversal
  (`04_substrate/sage/203_inplane_involution_checkerboard.sage:58-85`,
  `:105-158`).

The historical Chapter 16 record also states the intended composition
verbatim: the Hecke walk $T_Q$ hops the mirror array and degenerates into the
reflection at $Q=p$, while the zeros are the interference pattern of the
flipping (`16_riemann_hypothesis/proof.md:22092-22112`).

## Exact remaining theorem

The finite $P=167$ result is not yet RH.  The analytic radial coordinate has
since been fixed as $u_{P,n}=\log(P/n)$.  The global obligation is now one
coherent geometric statement, not three unrelated adapters:

> Construct a cofinal family of endpoint-odd golden packing sectors, including
> every lower shell at its horizon-relative coordinate, such
> that $\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P$ for every $n=Q^e\le P$.  On the
> resulting full carrier derive, from its complete Born square and endpoint
> involution, the finite identity
> $\mathcal T_{P,\chi}(f)=\operatorname{Var}_{P,\chi}(f)/8+
> \|A_{P,\chi}f\|^2$, with the energy and variance terms converging to
> $D_\Phi(f)$ and $\operatorname{Var}_\nu(f)$ for every compact even window.

Both missing factors matter.  Repeating only the two internal golden modes
returns to the finite-rank/scalar-covariance obstruction; retaining only the
discrete prime teeth violates the high-frequency bound above.  The full
packing interference should live on

$$
(\text{radial/throat continuum}\oplus\text{discrete shell teeth})
\ \otimes\
(\text{photon}\oplus\text{golden transverse pair}),
$$

which is exactly the vector-valued window slot already typed in
`RHClose/InvolutedBornWave.lean:167-278`.  Proving that the actual packing
supplies this cofinal spatial factor and the two analytic limits would feed the
existing `rh_of_golden_toothResolvedWindowLiftEstimates` consumer and imply RH.

`RHClose/GoldenHorizonRelativeKernel.lean` now proves that the lower-shell
radial form with weight
$\Lambda(n)/(\sqrt{nP}[1-(n/P)^2])$ converges to the Pólya archimedean energy
along every cofinal natural endpoint sequence, conditional on the displayed
compact taper regularity.  It also plugs this limit directly into the
`GoldenPrimeWaveFamily` endpoint sequence.  Thus the continuum limit itself
is no longer a free hypothesis; the packing derivation, taper exhaustion, and
the endpoint `1/8` Born-square decomposition remain.  See
`GOLDEN_HORIZON_RELATIVE_RADIAL_KERNEL_2026-09-12.md`.

The endpoint mirror is no longer a free two-weight ansatz.  In
`RHClose/GoldenHorizonMirrorBoost.lean`, reflection of the same radial kernel
gives $k(-u)=-e^{-u}k(u)$, normalized shares
$p_\pm=e^{\pm u/2}/(2\cosh(u/2))$, imbalance $\tanh(u/2)$, and residual
$\operatorname{sech}^2(u/2)$.  Their square roots are precisely the two Weyl
half-ratio amplitudes.  At $u=\log(P/n)$ the shares become exactly
$P/(P+n)$ and $n/(P+n)$.  The module then builds both complete oriented Hecke
waves over `1 <= n < P` (prime powers are selected by von Mangoldt base
coefficients), squares only after summation, and proves the
golden endpoint-interference identity with a nonnegative remainder.  The two
remaining identifications are the complete oriented norm with
$\mathcal T_{P,\chi}$ and the coherent odd norm with
$\operatorname{Var}_{P,\chi}$; see
`GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md`.
