# The Hartnoll orbit, Heegner, and golden-wave connections relevant to RH

19 September 2026. This source map follows Tom Blackburn's Chapter 5,
the [Hartnoll derivation audit](../DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md),
the [E₈/CM bridge](../E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md), and
[§9 of the Turok letter](../notes/Turok%20Correspondance/8_letter_to_send.md).
It corrects the route taken in the separate covariance-adapter diagnostic.
The equations below distinguish exact local arithmetic, fixed-level
Heegner results, the existing finite and analytic RH transfer lemmas,
and their remaining arithmetic matching hypotheses.

## One coefficient, three constructions

At outer prime level \(P\), choose a weight-two cuspidal Hecke eigenform
\(f_{P,i}\). For every **good base prime** \(Q\ne P\), its coefficient
\(a_{P,i}(Q)\) determines Satake roots
\(\alpha\beta=Q\), \(\alpha+\beta=a_{P,i}(Q)\). Deligne makes
\(\alpha,\beta=\sqrt Qe^{\pm i\theta_{P,i,Q}}\). Thus

\[
1-a_{P,i}(Q)t+Qt^2
 =(1-\sqrt Qe^{i\theta}t)(1-\sqrt Qe^{-i\theta}t).
\tag{1}
\]

With \(t=Q^{-s}\), Hartnoll–Yang's normalized fugacity is
\(r=\sqrt Q\,t=Q^{-(s-1/2)}\), so the charged oscillator uses the
same local factor with inverse-temperature parameter
\(\beta=s-1/2\) and imaginary chemical potentials
\(\mu_\pm=\pm i\theta/\beta\). This is an **exact factor identity**;
their BKL states are weight-zero level-one Maaß forms, whereas these
are weight-two forms at level \(P\). [Hartnoll–Yang, §6.1](https://arxiv.org/html/2502.02661v2#S6).

The exponent \(a\) in \(Q^a\) is the oscillator winding or Frobenius
power. [`FrobeniusTrace`](lean_rh_final/RHClose/FrobeniusTrace.lean)
proves that the local Euler-log derivative uses
\(\alpha^a+\beta^a=2Q^{a/2}\cos(a\theta)\). This power trace is
\(T_{Q^a}-Q T_{Q^{a-2}}\) for \(a\ge2\), distinct from the raw Hecke
coefficient \(a_{P,i}(Q^a)\). Thus the base walk is over prime \(Q\);
the powers are its required local fiber.

## Hartnoll's fermionic factor and directed flip orbits

For the **full** Brandt matrix \(B_{P,Q}=T_Q(P)\) of dimension \(H_P\),
put \(W_{P,Q}(t)=\det(I-tB_{P,Q}+Qt^2I)\). Its **cuspidal** factors are
the charged-pair Witten factors; the photon factor is exceptional. Set
\(u=t/(1+Qt^2)\). Matrix algebra gives, at every good \(Q\),

\[
\boxed{\det(I-uB_{P,Q})
 =\frac{W_{P,Q}(t)}{(1+Qt^2)^{H_P}}.}       \tag{2}
\]

For the nonnegative **directed** Brandt flip graph, Bowen–Lanford gives
\(\det(I-uB_{P,Q})=\prod_{[C]}(1-u^{\ell(C)})\), with \([C]\) primitive
directed \(Q\)-flip cycles. At \(P=167,Q=2\), the first exact counts are
\(4,23,10,57,56,294,348\) for lengths 1 through 7
([receipt 170](../11_qm_brandt_arithmetic/sage/170_euler_product_over_prime_flip_orbits.sage)).
Equation (2) is the exact bridge between that orbit product and the
charged-pair determinant, including its Jacobian. It does **not** equate
the directed flip cycles with Hartnoll's BKL billiard orbits or with
the rational prime labels. The [prior Hartnoll audit, §B6](../DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md)
already made this index-set distinction.

At a good \(Q\), the Brandt photon contributes
\((1-t)(1-Qt)\); the cuspidal modes contribute (1). Their product over
all good rational primes for one **fixed** level \(P\) has photon
Dirichlet series
\((1-P^{-s})(1-P^{1-s})\zeta(s)\zeta(s-1)\) in its convergent
half-plane, proved in
[`HeckeLOperator`](lean_rh_final/RHClose/HeckeLOperator.lean).
The bad prime \(Q=P\) has a degree-one Fricke factor and must be added
separately. The finite wave \(Q\le P\) is only a cutoff of this product,
and changing \(P\) changes the cusp forms. Neither operation is a
global RH theorem.
Hartnoll–Yang's Dirichlet boundary condition excludes their Eisenstein
continuum, whereas the Brandt photon is exactly the sector carrying
the zeta factor here. Their physical Hilbert-space construction does
not supply that photon transfer.

## A quadratic character connects phases to Heegner heights

For a fundamental negative discriminant \(D\), the twist
\(f_{P,i}\otimes\chi_D\) changes each good, unramified local factor
by \(a_{P,i}(Q)\mapsto\chi_D(Q)a_{P,i}(Q)\). With the canonical angle
\(\theta\in[0,\pi]\), \(\chi_D(Q)=-1\) gives
\(\theta\mapsto\pi-\theta\), i.e. a \(\pi\)-shift and exchange of the
two fugacity phases; \(\chi_D(Q)=+1\) leaves them unchanged. At
\(Q\mid D\) the primitive twist has a separate ramified factor. Thus
**one global quadratic character acts coherently on the entire prime
family of chemical potentials**, not on one selected oscillator.

At the level-167 golden form, for fundamental \(D<0\) coprime to 167,
the twist root-number calculation in the letter gives
\(\varepsilon(f\otimes\chi_D)=(D/167)\). A split
discriminant has even twist parity and may have a nonzero central
value; an inert one has odd parity and a forced central zero. Thus the
same \(\chi_D\) both shifts the local chemical phases and determines
which twist can enter the Heegner height calculation. Nonzero height
still needs the other Gross–Zagier hypotheses and a nonzero value.

At \(P=167\), the thesis's golden form and eligible Heegner
discriminants satisfy the stated Gross–Zagier normalizations. The
[Turok letter §9](../notes/Turok%20Correspondance/8_letter_to_send.md)
records the ratio, at each real place \(\sigma\),

\[
\frac{\widehat h_\sigma(y_D)}{\widehat h_\sigma(y_{-20})}
 =\frac{\sqrt{|D|}\,L(f^\sigma\!\otimes\chi_D,1)}
        {\sqrt{20}\,L(f^\sigma\!\otimes\chi_{-20},1)}.
\tag{3}
\]

The common derivative \(L'(f^\sigma,1)\) and period cancel in this
ratio. This is where the **same full collection of Hecke coefficients**
underlying the local Hartnoll phases enters the Heegner height, through
twisted Euler products and analytic continuation. It is not an equality
between one local occupation and one height.
[Gross–Zagier](https://math.bu.edu/people/svh/GZ1.pdf) concerns a
weight-two modular form and its Heegner point; it does not assert zeta RH.

The Heegner eligibility changes with outer level. The
[complete P,Q receipt](../04_substrate/sage/_out/216_golden_PQ_shell_sweep.json)
records \((D/P)\) for \(D=-20,-15,-43\): all three split at
\(P=23,107,167\), while the other tested golden levels have mixed
patterns. The level-167 point and its height ratios do not thereby
become points on the different newform varieties at those levels.

### The signed packet at 167

The weight-\(3/2\) Kohnen form in [receipt 110](../11_qm_brandt_arithmetic/sage/_out/110_kohnen_coefficients_are_the_heegner_multipliers.json)
has **signed** multipliers \(c_{-15}=-\varphi\), \(c_{-20}=1\),
\(c_{-35}=-1\), \(c_{-40}=\varphi\), and
\(c_{-43}=1-\varphi\) in its chosen real embedding. An
[exact Brandt check](sage/355_signed_heegner_brandt_packet.sage)
against the actual level-167 matrices finds that the Kohnen branch
\(T_3=-\varphi\) is paired with \(T_2=\varphi-1\), rather than with
\(T_2=-\varphi\). On the full two-dimensional golden block it also checks

\[
 T_3=-T_2-I,\qquad T_5=-I,\qquad T_7=T_2-2I,
 \qquad T_4=T_2^2-2I.
\]

For an eigenvector \(v_\sigma\), form the **Brandt candidate**
\(v_{D,\sigma}=c_D^\sigma v_\sigma\). Its normalized reciprocal-Eichler
cross pairing is \(c_D^\sigma c_E^\sigma\). At the Kohnen-\(\varphi\)
place the \((-15,-20)\) cross term is therefore \(-\varphi\), and the
coherent sum has norm ratio
\((c_{-15}+c_{-20})^2=(1-\varphi)^2=\varphi^{-2}\).
Replacing the coefficients by absolute values would instead give
\((1+\varphi)^2=\varphi^4\). The conjugate place gives the conjugate
ratios: \(c_{-15}^2=\varphi^2\) matches the letter's conjugate-place
height ratio, while its Galois conjugate \(\varphi^{-2}\) matches the
matter-place ratio. This is why the signs must survive until **after** all Heegner and
Hecke amplitudes have been added. The [saved exact output](sage/_out/355_signed_heegner_brandt_packet.json)
also records the characters \(\chi_D(Q)\) at \(Q=2,3,5,7\), including
the ramified zeros.
The character \(\chi_D(Q)\) changes the twisted Euler factors used in the
height calculation. On the fixed level-167 Brandt eigenline,
\(T_Qv_{D,\sigma}=a_\sigma(Q)v_{D,\sigma}\); multiplying this action by
\(\chi_D(Q)\) would instead describe a twisted automorphic representation
and is not the Heegner point's Hecke action on that same line.

For the literal window tooth \(g_n(t)=\operatorname{polyaLogShiftTooth}(f,n,t)\),
the candidate on one place has the form
\[
 \left\|\sum_D b_D\sum_{n<P}g_n(t)T_n v_{D,\sigma}\right\|_E^2
 =\|v_\sigma\|_E^2
   \left(\sum_D b_Dc_D^\sigma
       \sum_{n<P}g_n(t)a_\sigma(n)\right)^2.
\]
This is exact for the defined Brandt candidates and retains every signed
cross term and prime-power tooth. It becomes a Heegner **height** statement
only after identifying those candidates and their scalar normalization with
the Néron–Tate packet; the finite check does not make that identification.
The current `CanonicalCovarianceMatch` traces the **full** Brandt operator,
so this signed golden-line calculation alone supplies neither its photon nor
its complementary-cusp terms.

A [literal all-tooth window probe](sage/356_signed_heegner_logshift_probe.py)
tests this distinction at \(P=167\) using all 51 prime-power teeth
\(1<n<P\), the signed \(D=-15,-20\) combination, and two smooth even bump
windows. The [4,001-point result](sage/_out/356_signed_heegner_logshift_probe.json)
and [8,001-point check](sage/_out/356_signed_heegner_logshift_probe_8001.json)
agree at the displayed precision. An independent
[Wolfram kernel quadrature](sage/357_wolfram_signed_heegner_crosscheck.wls)
using the same source coefficients returns \(10.6156017857\) for the
variance ratio and \(20.1409662990,11.3044826651\) for the two place
ratios ([output](sage/_out/357_wolfram_signed_heegner_crosscheck.json)).
For bump radii \(0.7\) and \(1.2\), the
ratio of Pólya variances is approximately \(10.6156\); the corresponding
ratios of the two normalized signed golden-place energies are approximately
\(20.1410\) and \(11.3045\). A fixed positive combination of the two place
energies must have a ratio between those last two numbers. Thus the
**golden pair alone with fixed positive place scales** fails this two-window
finite test. Both quadratures are numerical evidence at one level, not a certified
inequality or an obstruction to a cofinal full-Brandt transfer. It makes the
complementary cusp, photon handling, and level-dependent transport substantive
parts of the proposed RH supplier.

## The two limits that must not be interchanged

Hartnoll–Yang average over **states at fixed prime \(Q\)**, obtaining a
Kesten–McKay/Plancherel law. The golden \(Q=2\) packet is only a marked
part of the full level-\(P\) cuspidal spectrum. Its measured dimension
share \(2m_P/(H_P-1)\) is:

| \(P\) | 23 | 67 | 107 | 167 | 191 | 199 | 251 | 383 | 461 | 499 | 677 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| share | 1 | .400 | .222 | .143 | .125 | .125 | .190 | .0625 | .0526 | .0488 | .0357 |

These are exact ratios from the finite census; they do not prove a
limit. If golden multiplicity stays bounded while \(H_P\) grows, an
unconditioned mode average loses the marked golden \(1/8\) packet.
Conversely, keeping only that packet loses the full complementary cusp
and the photon. A correct cross-\(P\) construction must carry the
marked golden orbit, all other modes, and the photon together.
The [level-251 quartic packet](../04_substrate/P251_QUARTIC_GOLDEN_SHELL_2026-09-19.md)
shows why the mark includes an orbit-copy/real-place choice: the
\(T_2\) golden factor has multiplicity two there, and \(T_3\)
resolves a quartic field rather than one scalar pair in
\(\mathbb Q(\sqrt5)\).

## The RH limit route already in the thesis

The finite side is assembled in
[`CompleteWaveTraceStitch`](lean_rh_final/RHClose/CompleteWaveTraceStitch.lean)
and [`GoldenHorizonTraceClose`](lean_rh_final/RHClose/GoldenHorizonTraceClose.lean):
the complete Hecke wave is squared after all \(Q^e<P\) teeth are included,
and its two-orientation energy equals one eighth of the coherent trace square
plus an explicit nonnegative mirror remainder. The Heegner-packet height
Gram is an arithmetic interpretation of this same complete square, with the
height normalization stated separately in
[`InvolutedBornWave`](lean_rh_final/RHClose/InvolutedBornWave.lean).

The analytic side is also present.
[`GoldenHorizonCovarianceQuadrature`](lean_rh_final/RHClose/GoldenHorizonCovarianceQuadrature.lean)
reduces the finite pair covariance to three radial moments and proves its
compact continuum limit. [`OctantVarianceProfile`](lean_rh_final/RHClose/OctantVarianceProfile.lean)
gives a canonical tapered Pólya density and proves its compact covariance
tends to Pólya variance. [`OctantEnergyProfile`](lean_rh_final/RHClose/OctantEnergyProfile.lean)
proves the canonical Lévy taper integral tends to full weighted energy.
These are actual limit theorems, not suggested future work.

The final arithmetic/operator inputs have exact names:
`CanonicalCovarianceMatch` equates the octant Hecke packet moment with the
finite horizon covariance asymptotically, and `CanonicalPackingMatch`
equates the orientation energy with the finite golden packing energy
asymptotically. The theorem
`riemannHypothesis_of_octantCanonicalMatches` consumes both matches and a
cofinal [`GoldenPrimeWaveFamily`](lean_rh_final/RHClose/InvoluteQToP.lean).
Those matches are hypotheses in the current source, not proved theorems;
the existing family type does not itself construct a cofinal arithmetic
inhabitant. The opening reset of
[`RH_PROOF_PATH_2026-09-11.md`](RH_PROOF_PATH_2026-09-11.md)
also notes that the older RH consumer does not use its stored
photon/golden/complement trace-wave fields to derive the window transport.
So the **route and its analytic limits are there**. The remaining claim is
the same-window arithmetic identification from the full Brandt packet,
including the photon and complementary cusp, to those canonical finite
horizon forms.

The [automorphic L-function bridge audit](L_AUTOMORPHIC_BRIDGE_2026-09-20.md)
records the Rankin–Selberg residue, signed arithmetic theta height
kernel, and the exact level-index normalization shared with arithmetic
Siegel–Weil, together with the projection and limit still to be shown.
