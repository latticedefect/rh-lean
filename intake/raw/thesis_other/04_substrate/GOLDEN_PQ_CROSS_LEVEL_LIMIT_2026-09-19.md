# Which cross-level limit the golden P,Q wave needs

19 September 2026. This follows Tom Blackburn's golden-prime and Hecke-wave
construction. The finite calculation below was prepared with AI assistance.
It tests one proposed transport mechanism and states the existing limit
obligation precisely; it is not an RH proof.

## 1. The finite cross-level test

The [P,Q sweep](E8_GOLDEN_PQ_SHELL_SWEEP_2026-09-19.md) gives an unramified
tooth \(q=P_i\) at every larger tested golden level \(P_j>P_i\), with 55
nonzero coefficients. That is a precise incidence relation. To test whether
these packets form a **direct Hecke-equivariant tower**, let \(E_P\) be the
intrinsic rational golden sector and ask for a nonzero rational matrix

\[
X:E_P\longrightarrow E_{P'},\qquad
T_q(P')X=XT_q(P)\quad(q=2,3,5,7).                 \tag{1}
\]

The [exact Sage check](sage/219_golden_cross_level_intertwiners.sage), using
the previously verified [quadratic sweep receipt](sage/_out/216_golden_PQ_shell_sweep.json)
and [quartic P=251 receipt](sage/_out/218_p251_quartic_shell_all_teeth.json),
solves the rational linear equations (1) for all 55 level pairs. The
[new receipt](sage/_out/219_golden_cross_level_intertwiners.json) records
147 passing checks. **Every simultaneous intertwiner space is zero.** The
first separating tooth is \(q=3\) for 52 pairs, \(q=5\) for two pairs, and
\(q=7\) for one pair. The later separations are \((383,461)\) and
\((383,677)\) at 5, then \((461,677)\) at 7. The intrinsic matrices
in this test are symmetric,
so the same zero result holds in the reverse direction by transposition.

For the ten simple quadratic sectors, \(T_2\) identifies each packet with
one line over \(F=\mathbb Q(\sqrt5)\). A map commuting with \(T_2\) is
\(F\)-linear. If even one shared \(T_q\)-coefficient differs between two
levels, its nonzero difference is invertible in \(F\), forcing \(X=0\).
At \(P=251\), \(T_3\) is irreducible quartic over \(\mathbb Q\), so it has
no common eigenvalue with the quadratic \(T_3\) restriction of any other
tested packet. This explains the exact linear-system result.

The [23/67 mod-11 Eisenstein congruence](GOLDEN_LEVELS_23_67_EISENSTEIN_LINK_2026-09-19.md)
is compatible with this finding: congruence after reduction modulo a prime
ideal is a different relation from a rational map satisfying (1).

## 2. The limit already on the Lean side

The controlling [proof-path reset](../16_riemann_hypothesis/RH_PROOF_PATH_2026-09-11.md)
distinguishes outer level \(P\), inner Hecke prime \(Q\), and prime-power
teeth \(Q^e\le P\). It permits a cofinal tower over **all prime levels**,
with empty golden-orbit fibers at nonresonant levels. The eleven strict
golden-factor levels below 1000 do not establish an infinite cofinal
subsequence of strict levels.

Given a cofinal enumeration \(P_k\to\infty\), every fixed prime \(Q\)
eventually belongs to the finite support \(Q\le P_k\). This is support
exhaustion only; it does not make the operators at different levels equal.
The analytic cutoff residual is

\[
R_{P_k}(f)=\mathcal E_{\Phi,\mathrm{Levy}}(f)
 +\sum_{n\le P_k}\frac{\Lambda(n)}{\sqrt n}\,J_n(f)
 -\frac18\operatorname{Var}_{\mu_\Phi}(f),             \tag{2}
\]

where \(J_n(f)\) is the normalized Pólya translated-square jump from
`WeightedJumpIdentity`. For a supplied cofinal family, Lean already proves
\(R_{P_k}(f)\to R_\infty(f)\) in
[`goldenPolyaLevelResidual_tendsto`](../16_riemann_hypothesis/lean_rh_final/RHClose/InvoluteQToP.lean).
The finite graph energy is nonnegative in the reciprocal-Eichler metric.

The missing limit is the **arithmetic-to-analytic comparison**, not the
analytic cutoff itself. The current tooth-resolved interface
[`GoldenToothResolvedWindowLiftEstimates`](../16_riemann_hypothesis/lean_rh_final/RHClose/ToothResolvedCarrier.lean)
requires level-fixed linear window lifts and one weight per prime-power tooth,
chosen before the window, such that

\[
\begin{aligned}
\alpha_{P_k}\,\mathcal E^{\rm Brandt}_{P_k}(U_{P_k}f)
   -\mathcal E_{P_k}(f)&\longrightarrow0,\\
\|U_{P_k}f\|_{P_k,\tau}^{2}
   -\operatorname{Var}_{\mu_\Phi}(f)&\longrightarrow0.       \tag{3}
\end{aligned}
\]

Its finite square-root adapter then gives a positive energy converging to
\(R_\infty(f)\). That conditional implication is already formalized. No
current receipt constructs these lifts and proves (3) over a cofinal tower.

**The form-type correction.** The raw coherent Brandt trace square is
\(\operatorname{tr}[(\sum_n c_nT_n)^2]
=\sum_{m,n}c_mc_n\operatorname{tr}(T_mT_n)\): a Gram form in the tooth
coefficients, with a tooth diagonal. By contrast, the actual
[`compactHorizonPairCovariance`](../16_riemann_hypothesis/lean_rh_final/RHClose/GoldenHorizonCovarianceQuadrature.lean)
is

\[
C_{P,R}(h)=\frac12\sum_{n,m\in S_{P,R}}w_{P,n}w_{P,m}
   (h_n-h_m)^2.                                      \tag{4}
\]

Every \(n=m\) summand is zero, and \(C_{P,R}(h+c)=C_{P,R}(h)\).
The associated Laplacian matrix still has a row-sum diagonal; “no tooth
diagonal” refers to the vanished equal-index pair summands.
Thus a termwise identification of the raw trace-product Gram with this
horizon Laplacian is not the desired bridge.

The matching Brandt quadratic type is
[`waveLaplacianQuadratic`](../16_riemann_hypothesis/lean_rh_final/RHClose/InvoluteQToP.lean):

\[
D_{P,r}(v)=\langle v,(d_{P,r}I-T_r(P))v\rangle_{\rm Eichler},
\qquad d_{P,r}=\begin{cases}\sigma_1(r)&r<P,\\1&r=P.\end{cases} \tag{5}
\]

If \(w_{P,i}\) are the positive Eichler weights, the Ward row sums and
\(T_r(i,j)/w_{P,i}=T_r(j,i)/w_{P,j}\) give the exact edge identity

\[
D_{P,r}(v)=\frac12\sum_{i,j}
  \frac{T_r(P)_{ij}}{w_{P,i}}(v_i-v_j)^2.       \tag{6}
\]

Expanding the right side proves (6): each square term contributes the
row-sum diagonal, and Eichler reversibility identifies the two copies.
This is the structural comparison with (4). Both forms annihilate constants;
their edge conductances and vertex sets still require an actual transfer.

The full through-level form sums (5) over every prime-power tooth
\(r\le P\), on the **whole Brandt class module**, with coefficient
\(\Lambda(r)/\sqrt r\). A window-dependent transfer from the horizon
shell profile may use one full-module vector for all teeth, or one vector
per tooth as in `ToothResolvedCarrier`; either version must be fixed
linearly before fitting individual windows. It must send a constant shell
profile into the common photon line at each tooth, so the Brandt
Dirichlet energy also vanishes on constants. The concrete comparison is
between the *assembled forms*, with their scale and cutoffs stated, not
between individual trace-product entries. The compact horizon shell
contains indices above \(P\) when \(R>0\), while the through-level
Brandt wave ends at \(P\); the transfer must account for that cutoff
difference as well.

The moving class-number issue is channel-specific.
[`BrandtEichlerTrace`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtEichlerTrace.lean)
splits good-index trace products into mass and Hurwitz-class terms.
[`BrandtPeterssonEdgeError`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtPeterssonEdgeError.lean)
proves vanishing of the **normalized Pólya edge-vector contraction** of
that class error, conditional on a supplied cofinal Eichler-trace tower;
the later [`BrandtVEdgeTrace`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtVEdgeTrace.lean)
result includes prime powers. This does not yet
identify those edge vectors with a constant-preserving transfer from
the horizon shell into the full Brandt Dirichlet form. The distinct
raw-lattice-window remainder in
[`BrandtClassRemainder`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtClassRemainder.lean)
is not known to vanish by its finite identity alone.

## 3. The universal mass channel across levels

There is a stronger cross-level relation already in the proof path than
the exceptional 23/67 residue congruence. Under the named Eichler trace
law, [`BrandtMassLink`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtMassLink.lean)
proves for good indices \(m,n\)

\[
\frac{12}{P-1}\operatorname{tr}(T_m(P)T_n(P))
 = M(m,n)+C_P(m,n),\qquad
M(m,n)=\sum_{d\mid(m,n)}d\,\mathbf1_{\square}(mn/d^2). \tag{7}
\]

The **same** mass kernel \(M\) occurs at every level: for distinct primes
\(q\ne r\), \(M(q,r)=0\), while \(M(q,q)=q+1\). Prime powers expose
an interaction hidden by the base-prime list: \(M(2,3)=0\), but
\(M(4,9)=1\) because \(4\cdot9\) is a square; within one prime,
\(M(2,8)=3\). These are exact consequences of (7), not independent
prime indices. In the prime-power
Plancherel basis \(V_{q^a}=T_{q^a}-T_{q^{a-2}}\) for \(a\ge2\), its
norm is \(q^{a-1}+q^a\) and distinct labels are orthogonal in the mass
form. The level-dependent \(C_P\) is the explicit Hurwitz-class term.
The [fixed-tooth receipt](sage/_out/223_fixed_teeth_brandt_mass_gram.json)
records the complete actual \(4\times4\) trace Grams for
\(q=2,3,5,7\) at all eleven tested levels, with 146 exact Ward,
Eichler, and symmetry checks. Those finite numbers illustrate (7); they
do not prove a cofinal limit. The **fixed-support** mass limit is already
proved, conditionally on the cofinal Eichler-trace family, in
[`BrandtSerreTrace.normalized_trace_sq_tendsto_mass`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtSerreTrace.lean).

The existing [`BrandtVEdgeTrace`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtVEdgeTrace.lean)
and [`BrandtVPhotonSplit`](../16_riemann_hypothesis/lean_rh_final/RHClose/BrandtVPhotonSplit.lean)
go further **conditionally**: on a supplied cofinal Eichler-trace tower,
they include every **good** prime-power tooth \(q^a<P\) and use the actual Pólya edge vectors
\(e_n(f)\). The moving class-error contraction obeys

\[
|\mathcal C_P(f)|\le\frac{10800}{P-1}
  \left(\sum_{n\ge1}n^5\|e_n(f)\|\right)^2,          \tag{8}
\]

whose right-hand sum is finite for each genuine Pólya window by the
already-proved rapid-tail result. Thus the normalized V trace Gram tends
to the full **prime** energy, and its rank-one photon contribution tends
to zero, leaving the complementary packet with that same limit. This is
a full prime-energy limit from all good teeth under its explicit tower hypotheses. It
does not identify that trace Gram with the horizon-shell Laplacian (4),
construct the tower, or supply the archimedean and variance limits with
the same transfer. Those are the remaining parts of the requested full
Brandt Dirichlet-form comparison.

**Index ledger through the endpoint.** The complete moving-wave support
walks the **base primes** \(q=2,3,5,7,11,\ldots\le P\). Each base prime
has a local power fiber \(q,q^2,q^3,\ldots\le P\). Thus
\(4=2^2\), \(8=2^3\), \(9=3^2\), and so on contribute; mixed composites
such as 6 have zero von-Mangoldt weight. In particular, the \(n=4\)
Brandt Dirichlet term carries coefficient \(\Lambda(4)/\sqrt4
=\log2/2\). The [complete P,Q receipt](sage/_out/216_golden_PQ_shell_sweep.json)
covers all **779** prime-power teeth through \(P\) across the eleven
documented levels (plus eleven identity controls). It checks the actual
Brandt restrictions at every one of the 13 and 28 teeth for \(P=23,67\).
The [P=251 certificate](sage/_out/218_p251_quartic_shell_all_teeth.json)
checks all 69 teeth on its full Brandt module.

The power \(4\) adds no independent base prime: at good \(q=2\), the
Hecke recursion gives \(T_4=T_2^2-2I\). The distinct Frobenius power
trace is \(\operatorname{Tr}(F_2^2)=T_4-2I=T_2^2-4I\), as proved in
[`FrobeniusTrace`](../16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean).
Its local Euler logarithmic derivative contains this power and every
higher \(2^a\), so the powers are needed for the exact explicit-formula
ledger. The Plancherel subtraction \(V_4=T_4-T_1\) retains that tooth
while removing the extra mass pairing between prime powers.

The through-level Dirichlet form in `InvoluteQToP` includes the bad-prime
tooth \(n=P\), with photon eigenvalue 1 and a Fricke involution. The
Plancherel `V` labels in
[`PrimePowerLabelSupport`](../16_riemann_hypothesis/lean_rh_final/RHClose/PrimePowerLabelSupport.lean)
stop at \(q^a<P\), since their mass/trace formula is the good-index one.
Their limit still equals the full Pólya prime energy: the single omitted
analytic term at \(n=P\) tends to zero along a cofinal prime sequence by
the proved summability of `fullWeightedPrimeTerm`. A finite
horizon-to-Brandt transfer must nevertheless state its treatment of
the actual \(T_P\) endpoint rather than silently replace \(\le P\) by
\(<P\).

## 4. What the finite test rules out and what it leaves open

The 55 exact zero-intertwiner calculations rule out a direct system of these
small golden eigenspaces with maps preserving all four low Hecke operators.
They do **not** rule out transport of quadratic forms, compatible embeddings
into a larger carrier, congruences modulo prime ideals, or weak spectral
limits. Such a transport would need to retain the photon, every golden copy,
the complementary cusp, and all cross-tooth terms before the level limit.

The existing [trace-moment audit](../16_riemann_hypothesis/RH_PROOF_PATH_2026-09-11.md)
also shows why simply averaging the Brandt trace over each level is
insufficient: its fixed-index limit gives coefficient 3 at \(n=2\) and 4
at \(n=3\) after the photon subtraction, whereas the Pólya jump needs its
window-dependent coefficient. A window-built quadratic Hecke form is the
specific object to compare in (3).

For a finite family of windows, the next measurable test is the *polarized*
energy and norm Gram matrices of one graph-fixed lift, including off-diagonal
entries and every \(Q^e\le P\). Convergence on test windows is evidence only;
an all-window statement needs a proven common lift, appropriate bounds, and
a cofinal family. The exact finite obstruction above tells us which direct
packet-map shortcut cannot supply that limit.

The [focused horizon-to-V audit](../16_riemann_hypothesis/HORIZON_V_TRANSFER_AUDIT_2026-09-19.md)
gives an exact finite mass-form adapter, isolates its class-number
remainder, and tests that remainder on the eleven documented levels.
