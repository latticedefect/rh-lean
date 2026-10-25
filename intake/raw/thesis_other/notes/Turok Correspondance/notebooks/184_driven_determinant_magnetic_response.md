# 184 — Can the spiral drive supply the magnetic-moment source?

Tom Blackburn's scientific construction. This is a finite, no-fit test of the operator
supplied by the spiraling-involution work, not a replacement lepton model.

**Result:** the drive produces an exact, calculable determinant response. On the positive
kernel branch its additive response is nonnegative, whereas the existing electron source
is negative. At the existing full-graph critical rate, its level-167 response at the
muon's fugacity is about 18,000 times smaller than the supplied muon source. This does
not derive the magnetic-moment arrays. It does supply a sign obstruction, a coupling-order
test, and an explicit two-rate susceptibility for any proposed physical connection.

## 1. Operator choice — retain the Laplacian and the shifted kernel

The dynamical Hamiltonian is

$$L=3I-B_2(167),\qquad H_\omega=L-\omega Q,\qquad L\mathbf1=0.$$

The original magnetic-moment equation, however, uses $P_0(u)=\det(I-uB)$, not
$\det(I-uL)$. In Laplacian variables its correctly driven kernel is

$$\boxed{K_\omega(u)=(1-3u)I+uH_\omega
=I-u(B+\omega Q).}$$

Replacing $B$ by $L$ inside $I-uB$ without changing the scalar shift would change the
undriven magnetic-moment equation, not merely correct a convention. The present receipt
checks the matrix identity directly.

The earlier determinant probe used $B-\omega Q$. Since $WBW=B$ and $WQW=-Q$, its
determinant equals that of $B+\omega Q$ for every rate. Thus the Laplacian correction
changes the drive-sign bookkeeping but **not this determinant response**. The corrected
complex-time cubic exit in Chapter 11 receipt 176 has the positive sign; that is a
different observable and is not re-edited here.

Sources: Chapter 11 receipts 173–174 and the corrected 176; Chapter 7's magnetic-moment
equation and correspondence receipt 183. The operator remains at level 167 throughout.

## 2. Exact determinant and response

The graph-selected $Q$ has diagonal entries $+1,-1,+1,-1$ on cells $(4,6,7,8)$ and zero
elsewhere. Its rank is four. Multilinearity bounds the determinant degree in $\omega$
by four, and the $W$ symmetry removes odd powers. Consequently

$$P_\omega(u)=P_0(u)+\omega^2P_2(u)+\omega^4P_4(u)$$

is an exact identity, not a small-rate truncation. The script reconstructs its integer
coefficients from rates 0, 1 and 2, then verifies rates -3 through 3. The full polynomials
are stored in the JSON receipt.

The additive term entering the magnetic closure is

$$\Delta\mathcal R(u,\omega)
=-u\,\partial_u\log\frac{P_\omega(u)}{P_0(u)},\qquad
\mu a=144+\delta+\mathcal R_0(a)+\Delta\mathcal R(a,\omega).$$

Thus replacing a supplied source by the drive would require comparing $\Delta\mathcal R$
with that source, not comparing a complex-time exit amplitude with a magnetic moment.
At quadratic order in rate,

$$\Delta\mathcal R=\omega^2S(u)+O(\omega^4),\qquad
S(u)=-u\,\partial_u(P_2/P_0),$$

with the exact fugacity expansion

$$\boxed{S(u)=4u^2+36u^4+10u^5+294u^6+224u^7+2544u^8+O(u^9).}$$

There is no constant term, no linear term, and no cubic term in this susceptibility.
The fourth-order rate coefficient begins $4u^4+54u^6+14u^7+564u^8$.
Writing $R=(I-uB)^{-1}$ gives an independent matrix check:

$$\frac{P_2}{P_0}=-\frac{u^2}{2}\operatorname{Tr}(RQRQ).$$

## 3. A sign obstruction, not just a numerical mismatch

Work in the positive Brandt metric, in which $B,Q,W$ are self-adjoint and $W$ is
orthogonal. A change to an orthonormal basis makes the following ordinary symmetric
matrix statements. Suppose $K_0$ and $K_{\pm\omega}$ are positive definite. Set
$A=u\omega K_0^{-1/2}QK_0^{-1/2}$. Then

$$\frac{K_{+\omega}^{-1}+K_{-\omega}^{-1}}2-K_0^{-1}
=K_0^{-1/2}A^2(I-A^2)^{-1}K_0^{-1/2}\succeq0.$$

The $W$ conjugacy makes the two driven inverse traces equal. Since
$\mathcal R_\omega=\operatorname{Tr}K_\omega^{-1}-15$, taking the trace proves

$$\boxed{\Delta\mathcal R(u,\omega)\ge0.}$$

For a nonzero drive and $u>0$ on this branch the inequality is strict. Reversing the
rate cannot reverse the sign. The same argument applies to any self-adjoint drive odd
under $W$, including arbitrary real combinations of the two pair generators. A negative
mixed coefficient does not evade positivity of the total response.

The supplied electron source is $\delta_{e,g2}=-0.2191449389898888\ldots$. Therefore this
**direct additive determinant-drive mechanism cannot supply that negative source** on
the positive branch. The sign theorem also applies at another level if its proposed
drive obeys the same hypotheses. No lepton-level drive has been constructed in this test.

This is not a no-go theorem for every electromagnetic vertex, subtraction scheme,
non-equilibrium observable, or coupling to other fields. Those would be different,
explicitly specified mechanisms; they cannot be silently identified with this trace.

## 4. No-fit scale comparisons

Two rates were fixed before comparison: $\omega=1$ is a normalization control, not a
physical prediction; $\omega^2=165/29$ is the existing full-graph critical rate from
receipt 173, not a rate chosen to match a magnetic moment. Using the historical
$\alpha^{-1}=137.035999084$ and the previously recorded lepton roots as fugacity probes:

| probe | source already supplied | $\Delta\mathcal R$ at $\omega=1$ | $\Delta\mathcal R$ at $\omega^2=165/29$ |
|---|---:|---:|---:|
| electron | -0.219144939 | $5.37925\times10^{-6}$ | $3.06062\times10^{-5}$ |
| muon | +0.556859015 | $5.43756\times10^{-6}$ | $3.09380\times10^{-5}$ |
| tau | 0 | $5.39583\times10^{-6}$ | $3.07006\times10^{-5}$ |

These are **level-167 scale probes**, not new predictions at levels 197, 263 and 349.
The muon critical-rate response is $5.556\times10^{-5}$ of the source magnitude, or
about 18,000 times smaller. A nonzero analogous drive would also require explaining how
the tau's zero-extra-source prescription is retained. No rate was solved for or fitted.

The critical rate does not generate a magnetic-kernel resonance. Its defining zero is
$\det H_\omega=0$, corresponding to $u=1/3$ in $K_\omega$. At the magnetic fugacity
$u\simeq0.00116$, the same zero-energy mode has kernel eigenvalue $1-3u\simeq0.9965$,
not zero. Every tested kernel has the conservative lower bound
$1-u(3+|\omega|)>0.99$. This follows from the row-sum-three spectrum of $B$ and
$\|Q\|=1$ in the positive metric.

As a solver control only, the level-167 zero-source roots are

| rate | root | shift from no drive |
|---|---:|---:|
| 0 | 0.001161447747220175… | 0 |
| 1 | 0.001161447790741552… | $4.35214\times10^{-11}$ |
| $\sqrt{165/29}$ | 0.001161447994843454… | $2.47623\times10^{-10}$ |

None of these is labeled an electron, muon or tau moment.

## 5. Coupling order and the two-channel correction

For fixed rate and no supplied source, let $s=\alpha/(2\pi)$. Solving
$a=s[1+\mathcal R(a)/144]$ as a formal series gives

$$a=s+\frac{\sigma_1}{144}s^2+
\left(\frac{\sigma_1^2}{144^2}+\frac{\sigma_2}{144}\right)s^3+O(s^4).$$

The drive leaves $\sigma_1$ unchanged and increases $\sigma_2$ by $4\omega^2$. Hence

$$\boxed{a_\omega-a_0=\frac{\omega^2}{36}s^3+O(s^4).}$$

This is the expansion of the finite closure, not an identification with continuum QED
loop coefficients. It differs from a fixed constant source, whose leading contribution
is $s\delta/144$. A proposed equivalence must specify the source's coupling dependence
or a physical rate law rather than match only at one value of alpha.

For independent rates, the quadratic susceptibility is

$$\Delta\mathcal R=\omega_1^2S_{11}+2\omega_1\omega_2S_{12}
+\omega_2^2S_{22}+O(\|\omega\|^4),$$

where

$$S_{11}=2u^2+24u^4+O(u^6),\quad
S_{22}=2u^2+20u^4+10u^5+O(u^6),\quad
S_{12}=-4u^4+O(u^6).$$

Thus the determinant does develop a mixed-rate contribution, although the cubic
complex-time exit coefficient in receipt 176 has none. They are different observables
and expansions. At fixed $\omega_1^2+\omega_2^2=\Omega^2$, the leading term is simply
$2u^2\Omega^2$, blind to the rate partition. Channel discrimination first enters here
at higher fugacity order. This is a constraint on a proposed channel-to-source map,
not a reason to invent a new source array.

## Validation and remaining work

**95 checks pass:** exact determinant reconstruction, Laplacian/kernel conversion,
metric and parity identities, inverse-trace checks, rate expansion, source comparisons,
and 240/400-bit root agreement. The inverse-convexity proof above is analytic; the
script additionally checks its sign and trace identity at an exact rational probe.
New exact identities are candidates for a Lean port; no Lean certification is claimed.

The useful next physical question is which electromagnetic observable, if any, selects
the magnetic source. Merely inserting this self-adjoint drive into the existing scalar
determinant does not do so. The level-167-to-lepton map, physical frequency units and
independent drive selection remain unspecified.

Run `sage -python 184_driven_determinant_magnetic_response.sage` from this notebook
directory. Exact polynomials and numerical receipts are saved in
`_out/184_driven_determinant_magnetic_response.json` and `.txt`.
