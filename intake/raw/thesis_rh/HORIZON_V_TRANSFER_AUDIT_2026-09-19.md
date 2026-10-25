# Horizon covariance to Brandt V packets: an exact finite adapter and its error

19 September 2026. This is a source-coupled follow-up to Tom Blackburn's
cofinal golden-prime RH programme. The finite algebra and diagnostic were
prepared with AI assistance. The adapter below is deliberately built to
match one mass form; it is **not** an arithmetic derivation of the horizon
transfer or an RH proof. It does not implement the Hartnoll prime-orbit,
chemical-potential, or Heegner connections and is a side diagnostic to
that source-led route.

## Controlling boundary

The [current proof-path reset](RH_PROOF_PATH_2026-09-11.md) requires a
concrete cofinal Brandt/Hecke tower and one window-dependent map that
carries the complete prime-power wave, photon, every golden copy, and
complementary cusp into the Pólya energy and variance limits. The
[`CoherentShellMatch`](lean_rh_final/RHClose/CoherentShellMatch.lean) and
[`WardCenteredMatch`](lean_rh_final/RHClose/WardCenteredMatch.lean) checks
rule out identifying a raw or Ward-centered trace square term by term
with horizon pair covariance. The latter is a squared-difference
Laplacian on shell profiles; the former is a Gram on Hecke coefficients.

The existing [`BrandtMassLink`](lean_rh_final/RHClose/BrandtMassLink.lean)
and [`BrandtPlancherelWindow`](lean_rh_final/RHClose/BrandtPlancherelWindow.lean)
give an exact mass kernel on the good-prime-power labels. For
\(V_{q}=T_q\) and \(V_{q^a}=T_{q^a}-T_{q^{a-2}}\) when \(a\ge2\), set
\(m_{q^a}=q^{a-1}+q^a\). Under the named Eichler trace law,

\[
\frac{12}{P-1}\operatorname{tr}(V_mV_n)
  =\delta_{mn}m_n+C_P(m,n),                           \tag{1}
\]

where \(C_P\) is the explicit class-number remainder. Equation (1) is
an identity of good indices coprime to \(P\), conditional in Lean on
`EichlerTraceTower`; it is verified from actual finite matrices on the
small saved controls. It is not an equality with horizon covariance.

## A finite mass-form adapter

Fix a finite lower-horizon set \(S_P\) of prime-power labels \(n<P\).
Take positive shell masses \(w_n\), for example the canonical compact
mass \((\Lambda(n)/n)\rho(\log(P/n))\), and let
\(W=\sum_n w_n>0\). For a shell profile \(h_n\), put

\[
\bar h=W^{-1}\sum_nw_nh_n,\qquad
\mathcal C_P(h)=\frac12\sum_{m,n}w_mw_n(h_m-h_n)^2
                =W\sum_nw_n(h_n-\bar h)^2.             \tag{2}
\]

Let \(M=\sum_nm_n\), and form the unit vectors
\(a_n=\sqrt{w_n/W}\) and \(b_n=\sqrt{m_n/M}\). Since their entries
are positive, the Householder reflection

\[
H=I-2\frac{(a-b)(a-b)^T}{\|a-b\|^2}
\quad(a\ne b),\qquad H=I\quad(a=b)                 \tag{3}
\]

is defined and sends \(a\) to \(b\). Define, **once the level and masses
are fixed**, the linear coefficient map

\[
x_n(h)=\sqrt{Ww_n}(h_n-\bar h),\qquad
c_n(h)=\frac{(Hx(h))_n}{\sqrt{m_n}}.                 \tag{4}
\]

It is independent of the particular window beyond the linear input
\(h\). Direct expansion gives three exact finite identities:

\[
c(\mathbf1)=0,\qquad
\sum_nm_nc_n(h)=0,\qquad
\sum_nm_nc_n(h)^2=\mathcal C_P(h).                  \tag{5}
\]

For the photon identity, \(a\cdot x=\sum_nw_n(h_n-\bar h)=0\), so
\(b\cdot Hx=a\cdot x=0\). The last identity follows from
orthogonality of \(H\). Thus \(A_P(h)=\sum_nc_n(h)V_n(P)\) kills the
Brandt photon, and (1) yields the exact residual equation

\[
\boxed{\frac{12}{P-1}\operatorname{tr}(A_P(h)^2)
       =\mathcal C_P(h)+
         \sum_{m,n\in S_P}c_m(h)c_n(h)C_P(m,n).}       \tag{6}
\]

This is a **finite algebraic normal form** for the missing comparison.
Because the reflection was chosen from the target weights, (5) alone
provides no evidence that the actual class remainder in (6) vanishes.
The map also mixes tooth labels and is not yet shown to preserve the
same prime-edge coefficients required by the energy and color legs.

[`BrandtCuspColumnProfile`](lean_rh_final/RHClose/BrandtCuspColumnProfile.lean)
turns a symmetric photon-free Brandt packet into weighted class-vertex
column profiles whose summed covariance is its trace square. Therefore
(6) can be read as a class-vertex covariance realization with the same
class remainder. It remains distinct from the horizon-shell covariance
until that remainder and the cross-space transfer are controlled.

## Exact trace inputs and numerical diagnostic

The [Sage source](../04_substrate/sage/224_horizon_v_transfer_probe.sage) and
[JSON receipt](../04_substrate/sage/_out/224_horizon_v_transfer_probe.json)
reconstruct a **rational newform trace Gram** from every PARI orbit at
each of the eleven documented golden levels. Identifying it with the
full Brandt trace Gram at all moving indices uses the standard
Brandt/newform correspondence; the script directly validates its
fixed-tooth controls. At every level its \(T_2,T_3,T_5,T_7\)
sub-Gram matches the independently
computed actual Brandt matrices from
[receipt 223](../04_substrate/sage/_out/223_fixed_teeth_brandt_mass_gram.json).
There are 190 passing checks, including the finite mass and photon
identities in (5) at numerical precision.

For the diagnostic only, take \(R=\log2\), lower teeth
\(P/2<n<P\), density \(\rho(u)=4\cosh(u/2)\Phi(u)\), and the even
profile \(h(u)=u^2\), plus two smooth even compact bump shapes
\(b(u)=\exp[-1/(1-(u/R)^2)]\) for \(|u|<R\) and zero otherwise,
and \(u^2b(u)\). The script truncates the rapidly convergent
\(\Phi\) series after sixteen terms and uses floating arithmetic for
the profile and reflection. The bump shapes have the regularity and
support of Pólya windows but are not Lean-verified `IsWindow` instances;
the numbers do not test the all-window theorem or the upper horizon.

| \(P\) | lower teeth | remainder / covariance: \(u^2\) | bump \(b\) | \(u^2b\) | worst mixture of the two bumps |
|---:|---:|---:|---:|---:|---:|
| 23 | 4 | +0.235 | +0.218 | -0.660 | 0.998 |
| 67 | 9 | -0.531 | -0.531 | -0.591 | 0.593 |
| 107 | 13 | -0.094 | -0.090 | -0.004 | 0.138 |
| 167 | 18 | -0.182 | -0.179 | -0.300 | 0.357 |
| 191 | 22 | -0.434 | -0.412 | -0.696 | 0.714 |
| 199 | 24 | -0.042 | -0.095 | +0.104 | 0.244 |
| 251 | 26 | +0.149 | +0.161 | +0.061 | 0.212 |
| 383 | 37 | -0.118 | -0.109 | -0.200 | 0.306 |
| 461 | 43 | -0.276 | -0.240 | -0.335 | 0.337 |
| 499 | 45 | -0.154 | -0.164 | +0.109 | 0.351 |
| 677 | 59 | +0.056 | +0.049 | -0.031 | 0.127 |

The final column uses the polarized \(2\times2\) covariance and Brandt
Gram matrices: it bounds **every linear mixture** of the two smooth
bumps, rather than checking each alone. The sign and size vary;
eleven levels give no convergence rate.
The existing [`BrandtVEdgeTrace`](lean_rh_final/RHClose/BrandtVEdgeTrace.lean)
does prove a vanishing class-error contraction for the *different*
Pólya \(L^2\) edge-vector family along a supplied cofinal Eichler tower.
Its rapid-tail bound does not apply to the moving lower-horizon
coefficients (4) without a new estimate; their support has \(n\asymp P\).

**An all-profile rank obstruction in this finite carrier.** Let \(N_P\)
be the number of positive lower-horizon masses and \(H_P\) the full
Brandt dimension. The horizon covariance (2) has rank \(N_P-1\).
The commuting Hecke matrices have at most \(H_P\) simultaneous real
eigenvalue coordinates, and their photon-free \(V\) combinations have
at most \(H_P-1\). In every one of these eleven tests,
\(N_P>H_P\): for example, \(N_{23}=4>3=H_{23}\) and
\(N_{677}=59>57=H_{677}\). Thus **no linear transfer into one
commuting photon-free Brandt packet can reproduce the covariance on
every arbitrary shell profile at those finite levels**. The normalized
class-error operator on the centered profile space has an exact
\(-1\) eigenvalue on a subspace of dimension at least \(N_P-H_P\);
the receipt's numerical eigenvalue checks confirm the predicted count.
Its measured all-profile operator norm is between 1.0 and 2.93,
and does not trend monotonically to zero in this census.

This is a finite-rank statement. It does not rule out convergence for
each fixed smooth window as \(P\to\infty\), nor a transfer into the
larger [`ToothResolvedCarrier`](lean_rh_final/RHClose/ToothResolvedCarrier.lean)
with separate class vectors at each tooth. Those cases need their own
same-coefficient construction and estimates.
For a fixed lower-band width \(R\), the prime number theorem and the
standard Brandt height asymptotic give
\(N_P/H_P\sim12(1-e^{-R})/\log P\to0\); proper prime powers contribute
less to this count. Thus the finite rank obstruction need not persist
cofinally. The order of limits matters: hold \(R\) fixed, take
\(P\to\infty\), then exhaust \(R\to\infty\).

The [post-rank receipt](../04_substrate/sage/_out/225_post_rank_v_class_error_probe.json)
checks two ordinary prime levels permitted by the all-prime outer-tower
route. At \(P=1009\), \(N_P=78<H_P=84\); at \(P=1601\),
\(N_P=117<H_P=134\). Their PARI newform trace Grams pass 32
actual Brandt product equalities, and the photon-free
class-error operator norms are approximately **2.239** and **2.336**.
The rank obstruction has disappeared, but a small all-profile error
has not appeared at these levels. This finite observation does not
decide whether the norm eventually tends to zero; that would require
a moving-support spectral estimate, far stronger than fixed-index
Serre equidistribution.
For the two smooth even bump shapes used above, the relative errors are
\((-0.053,+0.068)\) at 1009 and \((-0.022,+0.094)\) at 1601; the
worst relative errors on their two-dimensional spans are **0.245** and
**0.112**. Those smaller values explain why the large worst-case norm does **not** rule
out convergence for each fixed window. Two ordinary levels and two
uncertified numerical profiles provide no asymptotic proof.

## A scaling test for a second transfer candidate

The [moving-prime Brandt estimate](lean_rh_final/RHClose/MovingBrandtVariance.lean)
and the published [isogeny-graph spectral bound](https://arxiv.org/html/2308.13913v5)
give, after identifying the actual graph and its reciprocal-Eichler
normalization, for a good prime \(q\) in \(e^{-R}P\le q<P\), the
canonical Euclidean Markov operator \(\mathsf M_{q,P}\) and normalized
photon projector \(\Pi_P\) obey

\[
\left\|\mathsf M_{q,P}-\Pi_P\right\|_{\rm op}
 \le \frac{2\sqrt q}{q+1}
 \le \frac{2e^{R/2}}{\sqrt P}.                    \tag{7}
\]

Consequently any proposed transfer of the form
\(Z_P(h)=\sum_qd_{P,q}(h)(\mathsf M_{q,P}-\Pi_P)v_P\), with
\(\|v_P\|\le B\), satisfies

\[
\|Z_P(h)\|\le\frac{2Be^{R/2}}{\sqrt P}
                 \sum_q|d_{P,q}(h)|.                \tag{8}
\]

If the coefficient mass is \(o(\sqrt P)\), this class vector tends to
zero. For the class covariance normalized to stationary mass one, a
transfer whose covariance tends to a strictly positive
horizon covariance therefore needs coefficient mass of order at least
\(\sqrt P\), a different carrier, or a source outside the moving good
primes. This necessary scaling is a direct consequence of (7), not a
proof that every possible transfer fails. It sharpens the existing
[`ProfileEdgeVariance` growth condition](lean_rh_final/RHClose/ProfileEdgeVariance.lean).

## What remains

To promote (6) into the intended RH route requires, on one specified
cofinal arithmetic tower, a vanishing estimate on the **moving** class
remainder for genuine windows. For this adapter the exact first target is

\[
\forall R>0\ \forall f\text{ admissible},\qquad
\sum_{m,n\in S_{P,R}}c_m(f)c_n(f)C_P(m,n)
  \longrightarrow 0\quad(P\to\infty),                 \tag{9}
\]

with the linear rule (4) fixed before choosing \(f\). Neither the
existing fixed-support trace limit nor the rapid-tail edge-vector
estimate proves (9), because the support moves with \(n\asymp P\).
An appropriate moving-support Petersson or Eichler/Kloosterman estimate
for these **centered smooth coefficients** would address this exact
bilinear term; a bound only on each fixed Hecke index would not.
Beyond (9), the route needs a treatment of the upper compact
horizon shells and the ramified endpoint; and a proof that the **same**
window coefficient map supplies the prime energy, the corrected
quarter-variance/color trace, and the archimedean Lévy term. The
finite adapter and the eleven-level diagnostic do not supply those
theorems. The existing conditional RH consumers must not be cited as
unconditional conclusions.
