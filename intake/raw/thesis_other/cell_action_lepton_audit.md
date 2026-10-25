# Cell-action to lepton-Banach audit

Date: 2026-09-06

## Question

Can the scalar / black-hole-cell action already present in Chapters 4, 10, and 11 be integrated over its original fields to produce the charged-lepton closure

\[
n=b+\delta+c\left[\operatorname{Tr}\!\left(x(xI-B)^{-1}\right)-H\right],
\qquad x=\varphi^n,
\]

rather than merely admitting that closure as the stationary point of a constructed antiderivative?

## Sources checked

The relevant original computational sources were read in full:

- `04_substrate/sage/46_perfect_square_H2_dim0_scalar.sage`;
- `11_qm_brandt_arithmetic/sage/39_four_derivative_H2_krein.sage`;
- `11_qm_brandt_arithmetic/sage/21_probability_spine_ward.sage`;
- `11_qm_brandt_arithmetic/sage/51_ward_rowsum_under_ricci_flow.sage`;
- `11_qm_brandt_arithmetic/sage/59_sn2_inversion_on_the_object.sage`;
- `experiments/sage/cell_scale_ward_krein_model.sage`;
- `07_mass_spectrum/sage/07_lepton_tower.sage`;
- `experiments/sage/ch07_spectrum/04_lepton_exponents_are_vacuum_components.sage`;
- `experiments/sage/ch07_spectrum/05_lepton_phi_correction_factor_test.sage`;
- `fresh_derivation/40_action_and_banach/18_lepton_mass_from_lagrangian_inline.sage`.

The corresponding focused prose was checked in Chapter 4's dimension-zero/perfect-square and FKS-attractor sections, Chapter 10 section 10.1, and Chapter 11 sections 11.6.5--11.6.8d.

## Exact stationary equation

Let

\[
u=\varphi^{-n}=x^{-1},\qquad K(n,B)=I-uB,
\qquad P(u)=\det K(n,B).
\]

Then

\[
\frac{d}{dn}\log\det K
=(\log\varphi)\operatorname{Tr}\!\left[uB(I-uB)^{-1}\right]
=(\log\varphi)\left[\operatorname{Tr}\!\left(x(xI-B)^{-1}\right)-H\right].
\]

Therefore

\[
V(n;B)=\frac12(n-b-\delta)^2-
\frac{c}{\log\varphi}\log\det(I-\varphi^{-n}B)
\]

has

\[
V_n=n-b-\delta-c\left[\operatorname{Tr}\!\left(x(xI-B)^{-1}\right)-H\right].
\]

This identity is exact. It proves that the existing Banach step is unit-step gradient descent in the chosen coordinate. It does not identify the microscopic field whose functional integral gives this determinant.

## What integration of the original scalar gives

The original scalar scripts identify

\[
H_0=3I-B,
\qquad S_{\rm scalar}[\phi]=\frac12\phi^{T}H_0^2\phi
\]

(with the Brandt weight pairing where required). The Ward identity gives the constant zero mode, so a functional determinant must be primed or gauge-fixed. Integrating the nonzero real bosonic modes in Euclidean signature gives

\[
Z_{\rm scalar}\propto(\det{}'H_0^2)^{-1/2},
\qquad \Gamma_{\rm scalar}=-\log Z_{\rm scalar}
=+\frac12\log\det{}'H_0^2
=+\log|\det{}'H_0|.
\]

This fails to produce the lepton term for three independent reasons:

1. **Kernel:** it contains the fixed second-order kernel \((3I-B)^2\), not the mass-dependent first-order kernel \(I-\varphi^{-n}B\).
2. **Variable:** the original scalar action contains no modulus-to-hopping rule $u(n)=\varphi^{-n}$. At $u=1/3$, $I-uB=H_0/3$, but the lepton roots have $u=\varphi^{-n}\ll1/3$; the equality at one fixed value does not generate the mass map.
3. **Sign and coefficient:** a convergent real boson contributes $+\tfrac12\operatorname{Tr}\log K$ to the Euclidean effective action. The lepton potential requires $-\frac{c}{\log\varphi}\operatorname{Tr}\log K$. The Krein split changes the contour/phase problem but, by itself, does not turn an ordinary commuting Gaussian into this real negative log determinant.

A complex Grassmann Gaussian with kernel $K(n,B)$ would give

\[
Z_F=\det K,\qquad \Gamma_F=-\log\det K,
\]

which has the required sign. With an overall coupling or weighted multiplicity $c/\log\varphi$, it gives the determinant part of $V$ exactly. This is a constructive auxiliary-field representation, but that field, its normalization, and its coupling are not supplied by the original dimension-zero scalar / black-hole-cell action. In particular $c/\log\varphi$ is not an ordinary integer species count (muon $c=3/13$, tau $c=33/46$).

## Relation to the Chapter 10 effective action

Chapter 10 uses

\[
\Gamma_{10}(z)=-z+\log\det(zI-B)+122\log z.
\]

Since

\[
\log\det(I-B/x)=\log\det(xI-B)-H\log x,
\]

the lepton determinant is the **negative, (H\log x)-subtracted** Chapter 10 determinant, multiplied by (c/\log\varphi), and its dynamical coordinate is (n=\log_\varphi x). Chapter 10 supplies the same resolvent algebra, but not the required sign, subtraction, coefficient, or coordinate kinetic term. Thus the statement in the original lepton engine that this is the Chapter 10 Lagrangian mass coefficient is an identification, not a derivation by integrating the displayed Chapter 10 action.

The Ihara identity checked in Sage,

\[
\det(I-uB+2u^2I)=u^H\det((u^{-1}+2u)I-B),
\]

does provide an exact change between the Hashimoto chemical variable and the characteristic-polynomial variable. It does not replace (I-uB) by the scalar kernel (H_0^2), and it brings the quadratic local factors and their Jacobian/normalization terms that the chemical-response note already retains.

## Ricci coupling

For a declared matrix flow (B=B(\rho)), the constructed potential gives the exact mixed response

\[
V_{n\rho}=-c\,x\operatorname{Tr}(R\dot B R),
\qquad R=(xI-B)^{-1},
\]

and hence at a nondegenerate stationary point

\[
\frac{dn_*}{d\rho}=
\frac{c\,x\operatorname{Tr}(R\dot B R)}{1-F_n}.
\]

This is a valid coupling after (V(n;B(\rho))) is postulated. The original Ricci-flow action does not force it. The cell-scale Sage model gives a concrete obstruction: the exact initial Ollivier-Ricci edge velocity has a nonzero component outside all velocities induced by vertex scale fields (w_{ij}=x_iB_{ij}x_j). Therefore the Ricci tangent cannot generally be absorbed into the scalar cell scales used by the perfect-square action. Moreover, the unmodified edge-weight Ricci update splits row sums; Ward preservation requires the separately normalized/row-stochastic construction. A microscopic joint action would have to state which matrix enters the determinant and how Ward normalization is enforced throughout the flow.

## Missing assumptions for a genuine derivation

A derivation is available if, and only if, the following extra structure is supplied:

1. a dynamical lepton modulus (n) with tree action \(\tfrac12(n-b-\delta)^2\);
2. a first-order operator (K(n,B)=I-\varphi^{-n}B\), explaining why the golden mass coordinate controls the hopping strength;
3. fermionic/ghost auxiliary fields, or another explicit measure, producing (-\operatorname{Tr}\log K) rather than the bosonic (+\tfrac12\operatorname{Tr}\log K);
4. a derived normalization (c/\log\varphi) separately at levels 263 and 349;
5. a treatment of the Ward zero mode and positivity/contour of every determinant along the allowed path;
6. a joint geometric action whose variation gives the adopted Ollivier-Ricci tangent and specifies (B(\rho)) in the determinant while preserving the Ward normalization;
7. an independent origin for the digit term \(\delta\) and for the level-dependent backbones (b\). These are linear/source data in the potential and are not generated by the determinant.

Conditional on items 1--6, integrating the auxiliary Grassmann field gives the lepton determinant with the correct sign and varying (B) gives the previously computed Ricci susceptibility. In the sources checked, those items are not consequences of the original black-hole-cell scalar action. The strongest current statement is therefore: **the lepton Banach closure has an exact one-loop auxiliary-fermion representation and a consistent local Ricci response, but its microscopic identification with the existing perfect-square cell action remains assumption-dependent.**

Tier: exact determinant and Gaussian-sign statements are theorem-grade finite-dimensional algebra; source-to-source provenance and the proposed auxiliary-field interpretation are identification-grade; the previously saved root and Ricci sensitivities are computation-grade.

## Constructive normalized action

The sharper auxiliary action is

\[
 A[n,\bar\chi,\chi;S]
 =\frac{\log\varphi}{2c}(n-b-\delta)^2
 +\bar\chi K(n,S)\chi,
\]

with

\[
 u=\varphi^{-n},\qquad H=3I-S,
 \qquad K=(1-3u)I+uH=I-uS.
\]

One complex Grassmann multiplet gives

\[
 \int d\bar\chi\,d\chi\,e^{-\bar\chi K\chi}=\det K,
 \qquad A_{\rm eff}(n)=\frac{\log\varphi}{2c}(n-b-\delta)^2-\log\det K.
\]

Consequently

\[
 \frac{dA_{\rm eff}}{dn}
 =\frac{\log\varphi}{c}(n-b-\delta)
 -(\log\varphi)\operatorname{Tr}[uS(I-uS)^{-1}],
\]

and stationarity is exactly

\[
 n=b+\delta+c\operatorname{Tr}[uS(I-uS)^{-1}].
\]

Thus one Grassmann multiplet suffices: there is no fractional species number. The level-dependent factor $c$ is the inverse stiffness of the bare modulus. This is an exact constructive derivation of the existing mass map from the displayed auxiliary action. What remains to be derived from the black-hole cell is the origin of this first-order Grassmann sector and the stiffness, source, and hopping law.

The Ward mode is explicit. If $S v=3v$, then

\[
Kv=(1-3u)v.
\]

It contributes the determinant factor $1-3u$ and the response $3u/(1-3u)$. The subtraction by $H=\dim S$ in the original resolvent is exactly the rewrite from $\operatorname{Tr}[x(xI-S)^{-1}]$ to $\operatorname{Tr}[uS(I-uS)^{-1}]$; it does not remove the Ward mode. No priming is appropriate on the lepton domain $u<1/3$.

## Weighted local form and Berezin measure

Let $T$ be self-adjoint for a positive metric $G$,

\[
T^TG=GT,
\qquad S=G^{1/2}TG^{-1/2}.
\]

Set

\[
 \chi=G^{1/2}\eta,
 \qquad \bar\chi=\bar\eta G^{1/2}.
\]

Then the symmetric action becomes the spatially local weighted action

\[
 \bar\chi(I-uS)\chi=\bar\eta G(I-uT)\eta.
\]

Berezin variables transform inversely to commuting variables:

\[
d\chi=(\det G^{1/2})^{-1}d\eta,
\qquad d\bar\chi=(\det G^{1/2})^{-1}d\bar\eta.
\]

Hence the measure induced from the orthonormal variables is

\[
d\mu_G(\bar\eta,\eta)=(\det G)^{-1}d\bar\eta\,d\eta,
\]

and

\[
\int d\mu_G\,e^{-\bar\eta G(I-uT)\eta}
=(\det G)^{-1}\det[G(I-uT)]
=\det(I-uT)=\det(I-uS).
\]

There is no $\log\det G$ term with this geometrically induced measure. With a coordinate-fixed measure $d\bar\eta d\eta$, the same integral is $\det G\det(I-uT)$ and the effective action acquires

\[
-\log\det G.
\]

That term is independent of $n$ if $G$ is held fixed, so it does not alter the lepton stationary equation. It does backreact on any varied or Ricci-evolving metric. The choice between these two measures must therefore be stated as part of the joint geometry-field theory; the covariant induced measure is the unique one obtained by rewriting the orthonormal Grassmann integral.

For moving $G(\rho)$, metric-compatible transport satisfies

\[
\dot G=\Omega^TG+G\Omega.
\]

The simple choice $\Omega=\tfrac12G^{-1}\dot G$ works when $G$ and $\dot G$ are symmetric. It accounts for the moving basis and for the Jacobian above. Algebraic Ward conservation is a separate condition: one needs $T(\rho){\bf1}=3{\bf1}$. Then $K_T{f1}={\bf1}$ at every $\rho$, while the corresponding orthonormal Ward vector is $G^{1/2}{\bf1}$ and moves with the frame. Metric compatibility alone does not force the row-sum identity; the Ricci update must preserve or reimpose it.

A two-site check makes both points explicit. Take

\[
G=\operatorname{diag}(g_1,g_2),\qquad
T=\begin{pmatrix}3-a&a\\ (g_1/g_2)a&3-(g_1/g_2)a\end{pmatrix}.
\]

Then $T{\bf1}=3{\bf1}$ and $T^TG=GT$. Directly,

\[
\det[G(I-uT)]=(g_1g_2)\det(I-uT),
\]

so the induced factor $(g_1g_2)^{-1}$ cancels the metric determinant exactly. The Ward eigenvalue of both $I-uT$ and its equivalent form $(1-3u)I+u(3I-T)$ is $1-3u$. The determinant force includes the Eisenstein contribution $3u/(1-3u)$. The existing lepton trace uses the full spectrum and therefore includes it.

Finally, the scalar perfect-square kernel does not force the fermion kernel. Formally $H^2$ admits many square roots, including $\pm H$ on invariant subspaces, but the required kernel is

\[
K=(1-3u)I+uH,
\]

an affine function of $H$, not a square root of $H^2$. Squaring it gives $(1-3u)^2I+2u(1-3u)H+u^2H^2$, with extra constant and linear terms. A supersymmetric or Hubbard-Stratonovich construction could pair bosonic and fermionic operators, but the original $H^2$ scalar action alone neither selects this affine kernel nor fixes $u=\varphi^{-n}$.

## Addendum 2026-09-06 (Chapter 10 check; `CONNECT_CH10_OPUS_2026-09-06.md` B1, C1, C2; receipts `10_sm_lagrangian/sage/11`, `12`)

The Chapter 10 paragraph above is right on $P(z) = \det(zI - B)$ and on the rewrite, and wrong on "sign" and "subtraction": the saddle of $\Gamma_{10}$ is a maximum, and $-\Gamma_{10}(z) = z - 137\log z - \log\det(I - B/z)$ exactly, the constructive auxiliary action of this note with one complex Grassmann multiplet and coefficient $1$. Corrected paragraph, verbatim from the check:

Chapter 10 uses $\Gamma_{10}(z) = -z + \log\det(zI-B) + 122\log z$ with $P(z)=\det(zI-B)$, and its
saddle condition, multiplied through by $z$, is exactly the lepton fixed point at $c=1$ in the linear
coordinate: $z = (122 + H) + \operatorname{Tr}[B(zI-B)^{-1}] = 137 + \operatorname{Tr}[B(zI-B)^{-1}]$,
so the constant 122 *is* the $H\log x$ subtraction, $122 = 137 - H(167)$. Written as the functional that
descends to that saddle, $-\Gamma_{10}(z) = z - 137\log z - \log\det(I - B/z)$, which is the constructive
auxiliary action $A_{\rm eff} = \text{tree} - \log\det K$ of this note with one complex Grassmann
multiplet, $K = I - uB$, $u = 1/z$. Chapter 10 therefore already supplies the sign, the subtraction and
the determinant; what it does not supply is the harmonic tree $\tfrac{\log\varphi}{2c}(n-b-\delta)^2$, the
level-dependent inverse stiffness $c$ ($3/13$, $33/46$ against Chapter 10's $c = \log\varphi$), or the
hopping law $u = \varphi^{-n}$ that makes the coordinate a mass. The statement in the original lepton engine
that this is the Chapter 10 Lagrangian mass coefficient is still an identification, but the gap is now
exactly three named items, not five.

And the Grassmann sector itself is present in Chapter 10 as an operator: $K = I - uB = (1-3u)I + uL$ with $L = 3I - B$ the §10.2.1 Laplacian — a Wilson fermion on the isogeny graph with hopping $\kappa = u = m_e/m$ and critical hopping $\kappa_c = 1/3$ exactly at $167, 263, 349$; the Wilson bare mass $a\,m_W = \tfrac12(x - 3)$ vanishes at the photon. Of the seven missing items, the sign (item 3) is supplied by Chapter 10 at the vacuum level; the hopping law (item 2), the stiffness per level (item 4) and the tree (item 1) remain. *[theorem for the identities; computation for the numbers; identification for the Wilson reading]*

## Addendum 2026-09-07 (the derivation attempt from Hartnoll–Yang; `DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md`)

| item | status after the attempt |
|---|---|
| 1 tree $\tfrac12(n-b-\delta)^2$ | unchanged for the leptons; Chapter 10's $z^{122}e^{-z}$ is (scale)$^{k}\times$(BKL local volume) up to a shape factor, with $122$ unread in HY |
| 2 kernel and hopping law | **kernel derived** (HY's charged-fermion index over the Jacobian); hopping law **identified**: $u^2 = \varphi^{-2n}$ is $(2+\sqrt5)/5$ times the measure of the era-cylinder of $n$ golden eras of the BKL map, whose fixed point $1/\varphi$ has Lyapunov exponent $2\log\varphi$ = the height rung; needs the Born rule and a reason for the place $2$; **04:55: the Born-rule step is the weight-2 automorphy identity** — $u = j(M^n, 1/\varphi)^{-1} = \varphi^{-n}$ exactly, $u^2$ = the Jacobian of $n$ golden eras at the golden point, no constant (receipt `07/90`); still needed: why weight one, why the place $2$ |
| 3 fermionic sign | **derived**: HY eqs. (99)–(100) on the level's modes at $q = 2$ give $\det(I - tB + 2t^2I)$; the lepton kernel is that over $(1+2t^2)^H$ |
| 4 stiffness $c/\log\varphi$ | unchanged; HY's only multiplicity is $(p-1)/2 = \tfrac12$ at $p = 2$ ($0.4796$, $1.4908$ are near-misses) ; **05:20, receipt `07/92`: $c = k\,b/144$ with $k = 1$ (g-2), $3$ (muon, exact), $6$ (tau, $0.07\sigma$; the June $33/46$ is $k = 6.097$, set to the central value) — the open real number is now an open integer; prediction $m_\tau = 1776.8515$ MeV** |
| 5 Ward mode | unchanged; it is the Eisenstein mode HY's Dirichlet condition excludes |
| 6 joint action for the flow | unchanged; HY §7.3 is a programme |
| 7 $\delta$, $b$ | unchanged; no integer datum attached to a state in HY |
| (8) the level primes | unchanged; HY have no level-changing operation; the four rings do not all survive to $263$, $349$ |

