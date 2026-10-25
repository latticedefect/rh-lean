# The one-cell closure defect, its spectral coupling, and the Kerr clock

Tom Blackburn's construction and hypothesis. Direct calculation, 2026-09-08.

## Question and result

The starting picture is the thesis's rotating Myers–Perry cell lattice, not an abstract stack of identical root graphs. Energy is identified with collective flipping, observed time with projected bulk rotation, and the electron with a photon-like collective excitation one cell short of closure that turns back into a trapped configuration. The question is whether higher-energy excitations of that structure connect to the higher-dimensional Kerr rungs.

This receipt makes a first connection between the **existing local-defect operator** and the **golden mass channel**. A local defect at four particular Brandt sites couples the golden sector to the twelve-dimensional matter sector. Eliminating the latter gives an exact, energy-dependent two-mode operator. The calculation also distinguishes this coupling from a deformation of the existing triangle edge, and checks the Kerr rotation scales at dimensions 8, 16 and 24.

**What has not been obtained:** an identification of the collective one-cell deficit with one particular Brandt site or defect strength; a dimension-changing evolution law; or a muon/tau mass prediction. The explicit spectral construction below is a candidate mathematical component, not a completed physical derivation.

The companion Sage script passes **181 named checks**. Its rational matrices, site-by-site results, exact local resolvents and Kerr ratios are saved in the adjacent _out JSON and text receipts. No measured lepton masses enter this script.

## 1. The thesis answers what “one cell missing” means

Chapter 4 §4.3.4 and its receipt 10 give

$$
N_\gamma=\operatorname{lcm}(3,143)=429,\qquad
N_e=4\cdot107=428=N_\gamma-1.
$$

The two periods are the colour cycle and the phase cycle. The computation here retains both: after 428 steps their residues are \(2\pmod3\) and \(142\pmod{143}\), respectively. With \(\zeta_{143}\) the phase-step root of unity,

$$
\zeta_{143}^{429}=1,\qquad
\zeta_{143}^{428}=\zeta_{143}^{-1}.
$$

The residual phase is one inverse step, with magnitude \(2\pi/143\). Changing only how quickly the same steps occur changes the time to traverse the cycle, not these residues. A change in phase advance, coupling, participating configuration or boundary condition is needed to change the closure itself.

This is the thesis's **collective closure deficit**. It does not, by arithmetic alone, identify one of the fifteen ideal-class coordinates of \(B_2(167)\) as the missing physical node. The next calculation uses the separately existing site-defect model from receipt 057 to test whether such a connection could act on the golden channel. It does not silently equate the two descriptions.

Nor does order-three closure prove an SU(3) singlet. The colour-action and retained braid-twist distinctions of receipt 169 remain in force.

## 2. Use the actual operator and its physical positive metric

For \(B=B_2(167)\), compute the positive diagonal metric \(G\) satisfying

$$
GB=B^{\mathsf T}G.
$$

Thus the non-symmetric Brandt matrix is handled in its reversible inner product, not treated as Euclidean-symmetric. Let \(P_\gamma,P_g,P_b\) be its mutually orthogonal spectral projectors onto the uniform, golden and remaining matter sectors, of ranks 1, 2 and 12. The golden projector is constructed exactly by polynomial inversion modulo \(T^2+T-1\); no rounded eigenvectors are used.

The result reproduces the support already printed in Chapter 4 and checked in receipts 53 and 89:

$$
\operatorname{supp}P_g=\{4,6,7,8\}.
$$

In the basis

$$
u=e_4-e_6,\qquad v=e_7-e_8,
$$

the golden block is

$$
B_g=
\begin{pmatrix}0&-1\\-1&-1\end{pmatrix}.
$$

The basis vectors have equal norm and are orthogonal in \(G\). Their common normalization does not alter this matrix.

This support is **not a new discovery**. Its application to the local-defect coupling and effective operator is the present test.

## 3. Which local defects actually reach the golden channel?

Receipt 057 already uses a site perturbation \(B+VD_i\), where \(D_i=e_ie_i^{\mathsf T}\). Test every site, rather than selecting one that gives a desired outcome. The off-diagonal sector map is

$$
P_gD_iP_b.
$$

It has rank one exactly at sites \(4,6,7,8\), and is zero at the other eleven sites. At each of the four active sites,

$$
(P_g)_{ii}=\frac12,\qquad
(P_\gamma)_{ii}=\frac6{83},\qquad
(P_b)_{ii}=\frac{71}{166},
$$

and the squared coupling norm in the reversible metric is

$$
\operatorname{Tr}(P_gD_iP_bD_iP_g)=\frac{71}{332}.
$$

The existing CM receipt identifies the three shed corner sites as \(0\leftrightarrow D=-4\), \(11\leftrightarrow D=-3\), and \(12\leftrightarrow D=-7\). These labels are checked against current \(T_2,T_3,T_5,T_7\) diagonal fingerprints and Eichler weights, rather than trusting stored vertex numbers alone. All three have **zero golden overlap**. A diagonal perturbation there leaves the golden block unchanged, at any strength. This agrees with the thesis's existing surgery protection; removing a corner is not automatically the mechanism that generates a golden-channel mass.

### Keep the uniform mode as a separate condition

An unprojected site potential generally moves the uniform eigenvalue. To test coupling without moving that mode, set

$$
Q=I-P_\gamma,\qquad \widetilde D_i=QD_iQ.
$$

Then

$$
\widetilde D_i\mathbf1=0,\qquad
P_g\widetilde D_iP_b=P_gD_iP_b.
$$

So the local-defect coupling **can coexist algebraically** with an unchanged uniform eigenvalue. But \(QD_iQ\) is a nonlocal projected control, not a derived gauge-covariant microscopic interaction.

Conversely, defining the defect to live exclusively in orbit-b, \(P_bD_iP_b\), removes the golden coupling identically. The useful physical distinction is therefore between a defect that merely occupies the matter sector and one that mixes matter with the golden channel.

## 4. The resulting two-mode response is exact

Write

$$
r_{b,i}(x)=\bigl[P_b(xI-B)^{-1}\bigr]_{ii},
\qquad
D_{g,i}=P_gD_iP_g\big|_{\operatorname{im}P_g}.
$$

Eliminating the twelve matter coordinates of \(xI-B-VQD_iQ\) gives

$$
\boxed{
K_{g,i}^{\mathrm{eff}}(x)
=xI_2-B_g-\frac{V}{1-Vr_{b,i}(x)}D_{g,i}.
}
$$

This is a Schur complement: the local defect excites the matter sector, its response returns to the golden sector, and repeated returns supply the denominator. It is not a replacement mass formula fitted to the electron, muon or tau.

For sites 4 and 6,

$$
D_{g,i}=\begin{pmatrix}1/2&0\\0&0\end{pmatrix},
\qquad
r_{g,i}(x)=\frac{x+1}{2(x^2+x-1)}.
$$

For sites 7 and 8,

$$
D_{g,i}=\begin{pmatrix}0&0\\0&1/2\end{pmatrix},
\qquad
r_{g,i}(x)=\frac{x}{2(x^2+x-1)}.
$$

The matter responses are explicit rational functions with denominator the thesis's degree-twelve \(Q_b(x)\); their full coefficients are saved in the JSON. Sites 4/6 share one response and 7/8 share another. Thus the four sites produce **two paired response types**, not four distinct generations.

The determinant identity is

$$
\det(xI-B-VQD_iQ)
=(x-3)Q_b(x)[1-Vr_{b,i}(x)]
\det K_{g,i}^{\mathrm{eff}}(x).
$$

The script reconstructs the full degree-fifteen characteristic polynomial exactly at \(V=1/143\) and \(V=1\) for every active site, and independently verifies the rank-one determinant formula. The general displayed identity follows from the block elimination. At apparent poles of the separate factors it is interpreted by cancellation of the resulting rational expression.

**The strength \(1/143\) is a test value**, not a claim that a phase of \(2\pi/143\) equals a site potential. No phase-to-energy conversion has been derived. Also, \(x\) here is a spectral parameter: setting it equal to the mass ratio used in the Banach equation would be an additional identification.

## 5. A specific existing bond changes the golden modes without mixing sectors

The thesis singles out the triangle edge \(7\!-\!8\) among the four surgery edges. A row-sum-preserving weakening of this bond is

$$
B(\eta)=B+\eta(e_7-e_8)(e_7-e_8)^{\mathsf T}.
$$

It reduces the two off-diagonal entries and compensates on their diagonals. The golden sector remains invariant, with

$$
B_g(\eta)=
\begin{pmatrix}0&-1\\-1&-1+2\eta\end{pmatrix},
\qquad
\det(TI-B_g(\eta))=T^2+(1-2\eta)T-1.
$$

This is an explicit route by which changing a coupling already named in the thesis changes the golden spectrum while retaining the uniform mode. It differs from the single-site perturbation: this bond deformation does **not** couple golden and orbit-b modes. The analogous row-sum-preserving changes on the other three named surgery edges have zero golden action.

This is a controlled bond deformation, not the full normalized Ricci trajectory, and \(\eta\) has not been derived from the bulk excitation energy. Its value is to distinguish two mathematically different mechanisms: changing the golden block internally, or coupling it to the matter response.

## 6. Keep the three clocks distinct

The thesis's extremal equal-spin condition for even dimension is reproduced by a double root of the horizon polynomial. The horizon angular velocity follows from [Lü–Mei–Pope, equations (4.14)–(4.15)](https://arxiv.org/html/0811.2225v3#S4.SS2), with zero cosmological constant:

$$
a^2=(d-3)r_0^2,\qquad
\Omega_H=\frac{a}{r_0^2+a^2},\qquad
\Omega_Ha=\frac{d-3}{d-2},\qquad
\Omega_Hr_0=\frac{\sqrt{d-3}}{d-2}.
$$

| Dimension | Spin planes | \(r_0^2/a^2\) | \(\Omega_Ha\) | \(\Omega_Hr_0\) |
|---|---:|---:|---:|---:|
| 8 | 3 | \(1/5\) | \(5/6\) | 0.372678 |
| 16 | 7 | \(1/13\) | \(13/14\) | 0.257539 |
| 24 | 11 | \(1/21\) | \(21/22\) | 0.208299 |

Thus a comparison of “faster” changes depending on whether the spin-length parameter or the horizon radius is held fixed. At fixed dimension, rescaling \(r_0,a\) by \(s\) preserves extremality, scales the horizon mass parameter by \(s^{d-3}\), and scales \(\Omega_H\) by \(s^{-1}\). This is an algebraic consequence of the horizon equation, not a calculation of an excitation of the packed lattice.

The horizon angular velocity, collective involution rate, and projected observer clock therefore must not be substituted for one another without the thesis's coupling/projection map. Its energy-as-flips hypothesis is about the collective system; increasing a standalone black hole's mass is a different operation. Neither the table nor uniform rescaling supplies a transition law \(8\to16\to24\), and neither disproves such an effective transition of the coupled system.

## 7. What this attempt contributes

There is now an explicit conditional spectral bridge, rather than a statement that the sectors merely ought to interact:

**local defect → matter-sector return response → modified two-mode golden operator.**

There is also a distinct, already geometrically motivated bond route that deforms the golden polynomial without that mixing. The collective closure arithmetic and the Kerr clock constrain their possible physical interpretation, but do not yet choose between them.

The next physical matching problem is concrete: determine whether the 428/429 closure defect induces either of these operator changes, or the corresponding change in the enlarged matter/braid space; then determine how its strength depends on the projected bulk motion and cascade configuration. Only after that matching should the resulting poles or trapped-state energies be compared with the existing lepton mass construction. This receipt does not claim that assigning three dimensions, or multiplying all rates, already supplies three lepton masses.

### Source ledger and status

- Read Chapter 4 §§4.1.2, 4.1.3b (through the rotation-plane and Hecke discussion), 4.3.4, and the already-read dimensional/defect sections; Chapter 5 §5.5.8; Chapter 11 §§11.6.1–11.6.2.
- The four-site golden support and corner protection are existing thesis results, especially Chapter 4's receipt-89 discussion and Chapter 11's surgery/covariance discussion. They are reproduced, not claimed as new.
- Existing source scripts: Chapter 4 receipt 10; Chapter 11 receipts 53, 114 and 123c; experiments/ch14 receipt 057; correspondence receipt 169.
- The all-site coupling table, projected-defect Schur response and controlled triangle-edge pencil are exact calculations here. The identification of any of them with a physical electron or higher generation remains open.
- New finite rational identities are Sage-verified, not newly Lean-certified. Flag the projectors, coupling ranks/norms and two-by-two pencil for a finite-artifact Lean port.
