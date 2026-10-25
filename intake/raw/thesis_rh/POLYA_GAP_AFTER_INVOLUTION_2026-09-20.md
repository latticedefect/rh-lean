# Pólya gap after the photon and golden involutions

20 September 2026. A focused status note for Tom Blackburn's golden Brandt
programme. It separates a proved finite class-space inequality from the
all-window Pólya inequality equivalent to RH.

## 1. The exact target

For every smooth even compact admissible window \(f\), the target is

\[
\boxed{\frac18\operatorname{Var}_{\nu}(f)
       \le \mathcal E_{\Phi}(f),\qquad
       \mathcal E_{\Phi}
       =\mathcal E_{\rm Lévy}+\mathcal E_{\rm prime}.}
\tag{P}
\]

The measure is \(d\nu(w)=4\cosh(w/2)\Phi(w)\,dw\). The exact
[Pólya weighted identity](lean_rh_final/RHClose/PolyaWeightedIdentity.lean)
and [spectral-gap interface](lean_rh_final/RHClose/PolyaSpectralGap.lean)
prove
\[
\mathcal W(\Phi f)=
  \mathcal E_{\Phi}(f)-\tfrac18\operatorname{Var}_{\nu}(f),
\qquad
\text{(P) for every window}\ \Longleftrightarrow\ \mathrm{RH}.
\tag{1}
\]
These are theorem-grade equivalences. They do not establish (P).
The critical-line real part \(1/2\) is a spectral location;
\(1/8\) is the coefficient of this variance inequality.

## 2. What the finite involutions prove

Fix a prime outer level \(P>2\). Write \(B=B_2(P)\),
\(D=\operatorname{diag}(w_i)\) for its monodromy weights, and
\[
 S_P=D^{-1/2}BD^{1/2},\qquad
 u_P=D^{-1/2}\mathbf1,\qquad
 \Pi_P=\frac{u_Pu_P^T}{u_P^Tu_P},\qquad Q_P=I-\Pi_P.
\tag{2}
\]
The normalized fixed-generator flow has generator \(3I-S_P\).
Its kernel is the photon line, and the fixed step \(1/4\) tends to
\(\Pi_P\). Its complementary limit is \(Q_P\), the real photon
complement and, after complexification at the photon state, the
Hopf-horizontal projector. The
[level-167 exact receipt](sage/_out/366_ricci_hopf_photon_projector_167.json)
checks the operator and metric normalization; the
[all-prime finite census](sage/_out/367_all_prime_photon_hopf_flow_census.json)
checks the required matrix properties at all 166 prime levels
\(5\le P<1000\). This is a fixed spectral filter, not a theorem
about the nonlinear Ollivier or Chern–Ricci evolution.

For a class profile \(h\), put \(x=\operatorname{diag}(u_P)h\) and
\(\rho_i=u_{P,i}^{\,2}\), \(m=\sum_i\rho_i\). Then
\[
\|Q_Px\|^2
 =\sum_i\rho_i h_i^2
  -\frac{(\sum_i\rho_i h_i)^2}{m}.
\tag{3}
\]
This is class-set covariance and kills constants. The general
[Brandt covariance projector theorem](lean_rh_final/RHClose/BrandtCovarianceProjector.lean)
proves its numerator is
\(m\,\operatorname{diag}(u_P)Q_P\operatorname{diag}(u_P)\).

The published supersingular \(2\)-isogeny graph bound puts every
non-photon eigenvalue of \(S_P\) in
\((-2\sqrt2,2\sqrt2)\)
([Codogni–Lido, Theorem 1.4](https://arxiv.org/html/2308.13913v5)).
Consequently, for every real class vector \(x\),
\[
\boxed{
\langle x,(3I-S_P)x\rangle
 \ge(3-2\sqrt2)\|Q_Px\|^2
 >\tfrac18\|Q_Px\|^2
}
\quad\text{when }Q_Px\ne0,
\tag{B}
\]
because \(3-2\sqrt2-\tfrac18=(23-16\sqrt2)/8>0\).
For \(Q_Px=0\), both sides of the non-strict inequality are zero.
The proof decomposes \(x=\Pi_Px+Q_Px\), uses
\((3I-S_P)\Pi_P=0\), and diagonalizes \(S_P\) on the horizontal
space with the published eigenvalue bound.
This is a theorem-grade **finite Brandt class covariance gap** under
the published graph identification. It is not (P).

The second, golden projector \(\Pi_{\rm gold,P}\) yields the commuting
reflection \(J_{\rm gold,P}=I-2\Pi_{\rm gold,P}\).
The [exact eleven-level comparison](sage/_out/368_photon_golden_involution_split.json)
shows that at \(P=167\) the actual ramified operator is precisely
\(T_{167}(167)=J_{\rm gold,167}\). Together with the photon flow this
resolves \(15=1+2+12\) into photon, golden, and complementary cusp.
The finite class inequality (B) acts on the whole horizontal
complement; selecting the golden two-plane alone does not turn its
class variance into Pólya variance.

## 3. Why (B) cannot simply be renamed (P)

The two forms live on different spaces. The horizon variance uses
profiles on moving prime-power shell positions; (3) uses class
coordinates of one Brandt module. The
[horizon transfer audit](HORIZON_V_TRANSFER_AUDIT_2026-09-19.md)
gives an exact rank obstruction for arbitrary finite profiles:
at \(P=167\) the lower-horizon covariance has rank \(18-1=17\),
while a photon-free Brandt class module has rank \(15-1=14\).
No linear map into that single class module can reproduce the
horizon covariance on *every* finite shell profile at this level.
This does not exclude a cofinal limit for each fixed smooth window
or a larger tooth-resolved carrier.

The same audit constructs a finite Householder mass adapter, but its
trace square differs from horizon covariance by an explicit
moving class-number bilinear remainder. That adapter is chosen from
the target masses; neither its arithmetic origin nor vanishing of
the moving remainder is proved. The existing fixed-support trace
limit does not control indices \(n\asymp P\).

There is also a normalization trap. The direct two-orientation
parallelogram route implies a coefficient \(1/2\) against full
Pólya variance, four times the desired \(1/8\); the current
[proof path](lean_rh_final/RHClose/PROOF-PATH.md) therefore requires
the two preceding color half-averages before its final
parallelogram half. The local critical exponent \(1/2\) does not
replace the variance coefficient \(1/8\).

## 4. The sufficient global statement

A clean sufficient statement is already formalized by
[InvoluteQToP](lean_rh_final/RHClose/InvoluteQToP.lean).
For a cofinal level sequence, its finite complete-wave energy
\(\mathcal R_P(f)\) is nonnegative. If, for every window,
\[
 \mathcal R_P(f)-
 \left[\mathcal E_{\rm Lévy}(f)
       +\mathcal E_{{\rm prime},\le P}(f)
       -\tfrac18\operatorname{Var}_\nu(f)\right]
 \longrightarrow0,
\tag{4}
\]
then the bracket tends to
\(\mathcal E_\Phi(f)-\tfrac18\operatorname{Var}_\nu(f)\);
nonnegativity of \(\mathcal R_P(f)\) gives (P), hence RH by (1).
The Lean structure GoldenPrimeWaveDirichletMatch **assumes** (4).

To *derive* (4) without fitting its answer, one needs a canonical
window-to-Hecke profile \(A_Pf\), fixed linearly from the level's
arithmetic/geometry, with:

1. constants sent to the photon and every \(Q^e\le P\) included;
2. photon, every golden copy, and complementary cusp carried with
   their correct color/orientation factors and the same coefficients;
3. a controlled moving class-number remainder, aligned upper and
   lower horizon cutoffs, and the Lévy/archimedean contribution.

The photon and golden involutions give canonical sector projectors,
but do not construct this window map or prove (4).

**Current status:** (B), photon centering, and the level-167
endpoint/golden identification are exact. The construction and
estimates required for (4) have not been established. This note
does not claim a proof of (P) or RH.
