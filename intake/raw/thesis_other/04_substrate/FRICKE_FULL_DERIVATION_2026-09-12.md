# Full derivation of the specified Fricke–chiral mechanism

12 September 2026. Underlying thesis construction: Tom Blackburn.
Derivation, consolidation and verification prepared with AI assistance.

**Scope.** Starting with the thesis's specified three-pair exchange, level-167
Brandt matrix and actions, the calculations below derive the chiral lift,
channel evolution, chemical factor and full finite-graph resonance. No step
identifies an eight-coordinate lattice projection with a spacetime metric
reduction. The final paragraph states the precise Kerr identification used by
Chapter 4. Mathematical consequences of specified inputs are distinguished
from selection of those inputs by physics.

The algebra uses the Clifford square/polarization identities in vendored
`Mathlib/LinearAlgebra/CliffordAlgebra/Basic.lean` (`ι_sq_scalar`,
`ι_mul_ι_add_swap`) and block elimination in
`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`
(`Matrix.det_fromBlocks₂₂`). Both are under
`../16_riemann_hypothesis/lean_rh_final/.lake/packages/mathlib/`.
The SpherePacking and sibling ClassicalRH, RiemannHypothesis and
PrimeNumberTheoremAnd trees were also searched under Clifford, involution,
Schur and resolvent terminology. This is a mathematical derivation with exact
Sage checks, not a new Lean certificate.

## 1. Three pair exchanges give a chiral spinor lift

Use coordinate labels in \(\mathbb F_2^3\), with independent \(a,b,P\).
Fix \(0,P\), and swap the three pairs
\((a_i,a_i+P)\), where \((a_1,a_2,a_3)=(a,b,a+b)\).
Write
\[
n_i=\frac{e_{a_i}-e_{a_i+P}}{\sqrt2},\qquad
r_i=I-2n_in_i^T,\qquad U_8=r_1r_2r_3.
\]
The normals are orthonormal. Consequently \(U_8^2=I\),
\(\det U_8=-1\), and its even/odd dimensions are \(5,3\).

In the Euclidean Clifford algebra,
\(c(v)c(w)+c(w)c(v)=2\langle v,w\rangle I\). Define
\[
S_8=c(n_1)c(n_2)c(n_3).
\]
Reordering the second triple across the first produces three sign changes:
\[
S_8^2=(-1)^3 I=-I,\qquad S_8^\dagger=-S_8.
\]
If \(\Gamma_8\) anticommutes with each vector generator, then
\(\Gamma_8S_8=-S_8\Gamma_8\): the lift exchanges chiralities.
Moreover
\(-c(n)c(v)c(n)=c(v)-2\langle n,v\rangle c(n)\);
composition proves \(-S_8c(v)S_8^{-1}=c(U_8v)\). This verifies the lift of
the specified geometric exchange, not merely its square.

For the planar hexagon map, the three odd directions have images
\(u_1,u_2,u_3\) with \(u_1+u_2+u_3=0\). It kills one odd direction and
induces \(-I_2\), of determinant \(+1\). Thus the hexagon image discards
the orientation sign carried by the full exchange.

Choose \(t=e_0\), \(\gamma^0=c(t)\),
\(\gamma^i=-ic(n_i)\), \(\chi=c(t)S_8\). These obey the Lorentzian
Clifford relations, with \(\chi=-i\gamma^0\gamma^1\gamma^2\gamma^3\).
The chosen time direction and complex factors specify this representation;
they do not derive a spacetime signature from the Euclidean coordinates.
For four orthonormal spectator directions \(v_1,\ldots,v_4\), the commuting
involutions \(K_1=ic(v_1)c(v_2)\), \(K_2=ic(v_3)c(v_4)\) give
\(\Pi=(I+K_1)(I+K_2)/4\), an invariant rank-four projector.
On its range the existing isometry \(J\) satisfies
\[
J^\dagger J=I_4,\quad S_8J=JS,
\qquad S=\gamma^0\chi.
\]
The matrices and every entry of \(J\) are supplied in the
[Dirac restriction](FRICKE_DIRAC_CELL_ACTION_2026-09-12.md) and its receipt.
There are four such spectator sectors; the algebra does not choose one as
a physical cell. **[Theorem-grade algebra; computation-grade explicit map.]**

## 2. The actual Brandt carrier gives the same matrices

Take \(B=B_2(167)\), \(W=B_{167}(167)\), and
\(G=\operatorname{diag}(1/w_i)\), with \(B^TG=GB\).
The two nontrivial swaps of \(W\) are \((4\ 6)(7\ 8)\).
The connected active path has edges \((4,8),(8,7),(7,6)\).
Its bipartite charge is therefore, up to overall reversal,
\[
Q=e_4e_4^T+e_7e_7^T-e_6e_6^T-e_8e_8^T.
\]
In the weighted-isometric order \((4,7,6,8)\), with embedding \(E\),
\[
W_4=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix},\quad
Q_4=\begin{pmatrix}I_2&0\\0&-I_2\end{pmatrix},\quad
S=W_4Q_4=\begin{pmatrix}0&-I_2\\I_2&0\end{pmatrix}.
\]
Thus \(W_4=\gamma^0\), \(Q_4=\chi\), and \(S^2=-I\).
The map \(F=EJ^\dagger\) satisfies \(FS_8=WQF\), since
\(J^\dagger S_8=SJ^\dagger\) and \(ES=WQE\).

The hopping restriction is
\[
A=E^\dagger GBE=W_2\otimes T,\qquad
W_2=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
T=\begin{pmatrix}0&1\\1&1\end{pmatrix}.
\]
Direct multiplication gives \(T^2=T+I\), hence
\(\lambda_+=\varphi\), \(\lambda_-=-\varphi^{-1}\).
Normalized channel eigenvectors are
\(v_\lambda=(1,\lambda)^T/\sqrt{1+\lambda^2}\).
The two channels follow from the matrix; they are not fitted frequencies.
**[Computation-grade Brandt extraction; theorem-grade consequences.]**

## 3. Derive the phase generator and its action

Suppress the channel identity and set \(W=\sigma_x\), \(Q=\sigma_z\),
\(S=WQ=-i\sigma_y\). Since \(QW=-WQ\),
\[
R_\alpha=e^{i\alpha Q}=\cos\alpha I+i\sin\alpha Q,
\]
\[
R_\alpha WR_\alpha^\dagger
=\cos(2\alpha)W-i\sin(2\alpha)S.
\]
In particular \(W_{-\pi/4}=iS=\sigma_y\). For the centered active
operator \(aA+\nu Q_4\), a constant change of frame yields, in each channel,
\[
\boxed{H_\lambda=i a\lambda S+\nu Q.} \tag{1}
\]
Here \(a,\nu\) have energy units. Relative to
\(H=m_s\gamma^0+i m_pS-h\chi\), this is
\(m_s=0,\ m_p=a\lambda,\ h=-\nu\).

Start with the specified first-order action
\[
I[\psi]=\int\psi^\dagger(i\hbar\partial_t-H_0)\psi\,dt.
\]
Variation in \(\psi^\dagger\) gives \(i\hbar\dot\psi=H_0\psi\).
For \(\psi'=R_\alpha\psi\), differentiation gives
\[
i\hbar\dot\psi'
=\left(R_\alpha H_0R_\alpha^\dagger
+i\hbar\dot R_\alpha R_\alpha^\dagger\right)\psi'
=\left(R_\alpha H_0R_\alpha^\dagger-\hbar\dot\alpha Q\right)\psi'.
\tag{2}
\]
Thus the connection coefficient is fixed. A passive frame change alone
does not create a drive. For example \(H_0=mW\) gives
\(mW_{\alpha(t)}-\hbar\dot\alpha Q\), whose first term also varies;
one must not replace it by a constant \(imS\) for all time without an
additional prescription. Equation (1) is a constant-operator model in a
fixed frame. **[Theorem-grade, conditional on the stated action.]**

## 4. Solve the exchange dynamics

Because \((iS)^2=Q^2=I\) and \(\{iS,Q\}=0\),
\[
H_\lambda^2=\mathcal E_\lambda^2I,\qquad
\mathcal E_\lambda^2=a^2\lambda^2+\nu^2.
\]
Separating even and odd powers of the exponential gives
\[
U_\lambda(t)=\cos(\mathcal E_\lambda t/\hbar)I
-i\frac{H_\lambda}{\mathcal E_\lambda}
\sin(\mathcal E_\lambda t/\hbar).
\]
For \(Q|+\rangle=|+\rangle\), the charge term cannot contribute to the
negative-charge amplitude, while \(S|+\rangle=|-\rangle\). Consequently
\[
\boxed{P_{+\to-}(t)=\frac{a^2\lambda^2}{a^2\lambda^2+\nu^2}
\sin^2\!\left(\frac{t\sqrt{a^2\lambda^2+\nu^2}}{\hbar}\right).} \tag{3}
\]
For \(\nu=0\), \(U=\cos(a\lambda t/\hbar)I+\sin(a\lambda t/\hbar)S\),
so
\[
t_+=\frac{\pi\hbar}{2|a|\varphi},\qquad
t_-=\frac{\pi\hbar\varphi}{2|a|},\qquad t_-/t_+=\varphi^2.
\]
Two exchanges give \(-I\); four give \(I\). Simultaneous exact exchange
in both channels would require \(\varphi^2\) to equal a ratio of odd
integers, which is impossible. An energy eigenstate itself is stationary
up to phase; (3) specifies an initial charge state.
**[Theorem-grade for the isolated constant block.]**

## 5. Retain all fifteen cells: exact elimination

Partition the actual matrix, in the active/complement order, as
\[
B=\begin{pmatrix}A&L\\K&C\end{pmatrix},\qquad
Q_{15}=\begin{pmatrix}Q_4&0\\0&0\end{pmatrix}.
\]
The eleven complement indices are \((0,1,2,3,5,9,10,11,12,13,14)\).
Their metric is \(G_c\), with \(L=K^TG_c\).
For dimensionless spectral parameter \(z\) and charge coefficient \(q\),
the equations \((zI-B-qQ_{15})(x,y)^T=0\) imply
\[
y=(zI-C)^{-1}Kx,
\]
\[
\boxed{[zI_4-A-qQ_4-\Sigma(z)]x=0,\qquad
\Sigma(z)=L(zI-C)^{-1}K.} \tag{4}
\]
These expressions apply away from the spectrum of \(C\); the resulting
determinant identity extends as a polynomial identity after clearing poles.
Block triangular elimination proves
\[
\det(zI-B-qQ_{15})
=\det(zI-C)\det[zI_4-A-qQ_4-\Sigma(z)]. \tag{5}
\]
The complete rational entries of \(\Sigma\) are recorded in the
[new receipt](sage/_out/fricke_full_derivation_2026_09_12.json).
In charge order, \(\Sigma=\left(\begin{smallmatrix}M&M\\M&M\end{smallmatrix}\right)\).
Thus it annihilates \((v,-v)\), whereas it acts on \((v,v)\).
It does not generally commute with \(A\); the environment can mix its
golden channel labels.

At \(z=3\), exact elimination gives
\[
M(3)=\frac1{58}\begin{pmatrix}54&4\\4&25\end{pmatrix},
\qquad \det(3I-C)=1044.
\]
Use the orthonormal Fricke parity basis
\(F_\pm=2^{-1/2}(I_2,\pm I_2)^T\). Then
\(A\mapsto\operatorname{diag}(T,-T)\), and \(Q_4\) exchanges the parity
blocks. Equation (4) becomes
\[
\mathcal K(q)=\begin{pmatrix}K_+&-qI_2\\-qI_2&K_-\end{pmatrix},
\quad
K_+=\frac{33}{29}\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
\quad K_-=\begin{pmatrix}3&1\\1&4\end{pmatrix}. \tag{6}
\]
Since \(\det K_-=11\) and
\(K_-^{-1}=\frac1{11}\left(\begin{smallmatrix}4&-1\\-1&3\end{smallmatrix}\right)\),
\[
\begin{aligned}
\det\mathcal K(q)
&=11\det(K_+-q^2K_-^{-1})\\
&=q^4-\frac{165}{29}q^2.
\end{aligned}
\]
Multiplying by the complement determinant derives the full result:
\[
\boxed{\det(3I-B-qQ_{15})=36q^2(29q^2-165).} \tag{7}
\]
Hence the nonzero resonance is exactly \(q^2=165/29\).
This derivation includes the entire graph and exhibits where 29 and 165
enter, through its Schur complement and odd-sector inverse.

It also gives a full zero mode. At \(q^2=165/29\), take unnormalized parity
coordinates \(e=(2,-3)^T\), \(o=q(1,-1)^T\). Direct substitution gives
\(K_+e=qo\), \(K_-o=qe\). Therefore
\[
x=\begin{pmatrix}e+o\\e-o\end{pmatrix},\qquad y=(3I-C)^{-1}Kx
\]
solves the original fifteen equations. In original site order the vector is
\[
\left(\frac{43}{29},\frac{43}{29},\frac{33}{29},\frac{53}{29},
2+q,\frac{43}{29},2-q,-3-q,-3+q,
\frac{23}{29},\frac{13}{29},\frac{33}{29},\frac{23}{29},
-\frac{67}{29},-\frac{27}{29}\right)^T. \tag{8}
\]
Normalize it using \(G\). This is an actual finite-graph mode, with no
shell-to-spinor identification needed. **[Computation-grade exact extraction;
theorem-grade block algebra.]**

For dynamics, the same elimination is exact but has memory. For any chosen
constant weighted-Hermitian full Hamiltonian with blocks \(H_{aa},H_{ac},
H_{ca},H_{cc}\), solve the complement equation and substitute:
\[
\begin{aligned}
i\hbar\dot x(t)={}&H_{aa}x(t)+H_{ac}e^{-iH_{cc}t/\hbar}y(0)\\
&-\frac{i}{\hbar}\int_0^t H_{ac}e^{-iH_{cc}(t-s)/\hbar}H_{ca}x(s)\,ds.
\end{aligned} \tag{9}
\]
The full propagator is \(e^{-itH/\hbar}\); its active component is determined
by (9). For the thesis convention \(H=\varepsilon_0(3I-B-qQ_{15})\),
the centered active coefficients in (1) are \(a=-\varepsilon_0\),
\(\nu=-\varepsilon_0q\). The scalar \(3\varepsilon_0I\) changes only a
common phase. Dropping the memory term is a separate approximation, not part
of the full derivation.

## 6. Locate the existing coherent state in this family

Before the quarter-phase frame, a single channel has
\[
H_\lambda(\alpha)=m\cos(2\alpha)\sigma_x
-m\sin(2\alpha)\sigma_y+\nu\sigma_z,
\qquad m=a\lambda.
\]
Its Bloch vector is \(\boldsymbol b=(m\cos2\alpha,-m\sin2\alpha,\nu)\).
For \(m>0\), choose \(\alpha=-\pi/8\), \(\nu=m/\sqrt2\). Then
\(H=m(\sigma_x+\sigma_y+\sigma_z)/\sqrt2\), whose positive eigenprojector is
\[
\rho_{111}=\frac12\left(I+\frac{\sigma_x+\sigma_y+\sigma_z}{\sqrt3}\right).
\]
Since \(\rho_{111}^2=\rho_{111}\), this is the pure state
\[
|\psi_{111}\rangle=
\sqrt{\frac{1+1/\sqrt3}{2}}|+\rangle
+e^{i\pi/4}\sqrt{\frac{1-1/\sqrt3}{2}}|-\rangle,
\quad \frac{p_+}{p_-}=2+\sqrt3. \tag{10}
\]
The necessary polar-axis condition is exactly \(m^2=2\nu^2\), with the
displayed phase/sign conditions fixing the particular \([111]\) ray.
A further frame rotation \(R_{-\pi/8}\) sends this same Hamiltonian to
\(m\sigma_y+\nu\sigma_z\), and its state to Bloch vector
\((0,\sqrt{2/3},1/\sqrt3)\). Its probabilities are unchanged.

This supplies the explicit active-carrier eigenstate condition corresponding
to Chapter 4's shell-spinor formula. Equating their physical carriers or
selecting \(\nu=m/\sqrt2\) is an additional identification. Nor does this
stationary state itself flip: a separately prepared charge state under that
biased Hamiltonian has maximum transition probability \(2/3\), by (3).
**[Theorem-grade conditional state construction; identification-grade shell match.]**

## 7. Chemical action and prime factors

The charged oscillator construction of
[Hartnoll–Yang §6.1](https://arxiv.org/html/2502.02661v2#S6.SS1) uses
\(H_p=(\log p)(N_++N_-)\), \(Q=N_+-N_-\).
Summing the two geometric occupation series, for \(|r|<1\), gives
\[
Z_p=\sum_{j,k\ge0}r^{j+k}e^{i\theta_p(j-k)}
=\frac1{(1-re^{i\theta_p})(1-re^{-i\theta_p})},\qquad r=p^{-s}.
\]
Its unit-period Euclidean action has Fourier kernel
\(k_n=(s\log p)^2+(2\pi n+\theta_p)^2\).
Writing \(m=s\log p\), \(\eta_n=2\pi n+\theta_p\), the algebra above gives
\[
D_n=mW+\eta_nQ,\quad D_n^2=k_nI,
\quad R_{-\pi/4}D_nR_{-\pi/4}^\dagger=imS+\eta_nQ. \tag{11}
\]
These are dimensionless kernel parameters. The frame angle and chemical
holonomy are distinct. The square root is auxiliary: \(\det D_n=-k_n\),
whereas the original complex bosonic Gaussian contributes \(k_n^{-1}\).
It does not replace the oscillator Hamiltonian or establish fermionic statistics.

For the weight-two golden factors at \(p=2\), set
\(r=\sqrt2u\), \(b_j=2\sqrt2\cos\theta_j\).
The actual odd block is \(B_g=-T\), with
\(b_1=\varphi^{-1}\), \(b_2=-\varphi\), so \(b_1+b_2=-1\),
\(b_1b_2=-1\). Therefore
\[
\begin{aligned}
\prod_{j=1}^2(1-b_ju+2u^2)
&=(1+2u^2)^2+u(1+2u^2)-u^2\\
&=1+u+3u^2+2u^3+4u^4\\
&=\det(I-uB_g+2u^2I).
\end{aligned} \tag{12}
\]
This is the exact local chemical/determinant match in the specified
normalization. A single prime factor is not a derivation of an entire global
Euler product or of a Kerr metric. **[Theorem-grade factorization.]**

## 8. Neighbour interaction from the existing positive pair action

Receipt [203](sage/203_inplane_involution_checkerboard.sage) defines
\(Z_g=(2B_g+I)/\sqrt5\), \(J_g=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)\),
\(X_g=J_gZ_g\). They satisfy \(Z_g^2=X_g^2=I\),
\(Z_gX_g=-X_gZ_g\). Rotate both channels with
\(R(\theta)=e^{\theta J_g}\). For opposite frames use the specified
transporter \(J_g\) and energy
\[
E_{ij}=\frac\kappa8\sum_{O=Z_g,X_g}
\|O_jJ_g-J_gO_i\|_F^2.
\]
Here \(O_i=R_iOR_i^T\) and \(O_j=-R_jOR_j^T\).
Since \(J_gOJ_g^{-1}=-O\), each residual has the norm of
\(R_iOR_i^T-R_jOR_j^T\). A rotated involution winds at twice the angle,
so each squared norm is \(8\sin^2(\theta_j-\theta_i)\). Summing gives
\[
\boxed{E_{ij}=2\kappa\sin^2(\theta_j-\theta_i).} \tag{13}
\]
Near equal phases, \(V=2\kappa\sum_{\langle ij\rangle}
(\delta\theta_j-\delta\theta_i)^2+O(\delta\theta^4)\), hence
\(\operatorname{Hess}V=4\kappa L\). The connected 72-cell graph has one
uniform zero mode and 71 positive relative modes for \(\kappa>0\).
If the optional kinetic term is \(\rho\sum_i\dot\theta_i^2/2\), its
Euler–Lagrange equation is
\[
\rho\ddot\theta_i=-2\kappa\sum_{j\sim i}\sin2(\theta_i-\theta_j),
\qquad \Omega_\ell^2=4\kappa\lambda_\ell(L)/\rho
\]
after linearization. This retains receipt 203's kinetic assumption and fixed
transporter condition. Adaptive links can remove the cost. These are the
existing neighbour-model consequences, without identifying its real frame
angle with the chemical holonomy. **[Theorem-grade conditional pair model.]**

## 9. Exact physical scope and verification

Equations (1)–(13) derive the specified finite mechanism, including its full
graph coupling, explicit resonance state, chemical factor and conditional
neighbour dynamics. Chapter 4 already supplies a stationary rotational
generator \(H-\Omega J\). Its equal-spin extremal Kerr calculation gives
\(\Omega_H=(d-3)/((d-2)a_K)\) for even spacetime dimension \(d\ge4\),
hence \(5/(6a_K)\) in 8D and
\(1/(2a_K)\) in 4D, in its geometrized units. The Kerr length \(a_K\) is
distinct from the hopping energy \(a\). Chapter 4's equal-spin bias discussion
explicitly labels \(\omega_g=\Omega_{\rm Kerr}\) as an identification to
establish. The calculations here do not change that status or assert an
Elser–Sloane reduction of Einstein's equations.

The new [Sage calculation](sage/fricke_full_derivation_2026_09_12.sage) passes
**29 exact checks**, including the symbolic full-graph elimination, resonance
and all fifteen components of (8), and the coherent-state/frame conditions.
It also verifies the source hashes of the four existing receipts (21, 37,
23 and 27 checks respectively); those four calculations were not rerun here.
No numeric fit or physical-unit calibration enters the new finite calculation.
