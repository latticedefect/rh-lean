# The chiral Fricke lift in the existing Dirac action

Date: 2026-09-12. Author of the underlying thesis construction: Tom Blackburn;
this calculation and exposition were prepared with AI assistance.

**Result and scope.** The previously constructed three-reflection lift admits
an explicit restriction to the four-component Clifford representation already
used in Chapter 10. In that representation the *same lift* is
\(S=\gamma^0\chi\), where \(\chi\) is Chapter 10's chirality matrix.
A constant pseudoscalar mass term generates this exchange exactly at rest.
This proves a conditional field-level mechanism and its exchange time; it
does not alone determine the coupling, select the physical cell field or derive
a Kerr oscillation. The subsequent [phase match](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md)
extracts the existing channel coefficients and a restricted arithmetic
intertwiner. The finite Brandt operator and this spinor lift retain explicitly
specified carriers throughout the calculation.

## 1. Sources and the reduction being used

The input is the [three-reflection chiral lift](FRICKE_CHIRAL_MECHANISM_2026-09-12.md),
including its explicit two-Fano coordinate construction. The target is the
four-component representation in [Chapter 10 §10.3.3](../10_sm_lagrangian/chapter.md#sec:clifford-from-chiral)
and [DiracCliffordRep.lean](../lean/Framework/Relativity/DiracCliffordRep.lean).
The latter explicitly distinguishes its Clifford algebra theorem from the
identification with four named Brandt vertices. Its Lean proofs were read but
not rebuilt in this calculation; the matrices are independently checked here.
The reduction uses the Clifford anticommutator and an invariant spinor
projector. It uses neither an Elser–Sloane metric reduction nor a replacement
of the Fricke exchange by the spectral triple's grading.

For standard Dirac adjoints, chirality and bilinears, see
[Tong, *The Dirac Equation*, §§4.2–4.4 and 4.6](https://www.damtp.cam.ac.uk/user/tong/qft/four.pdf).
The exchange below includes a chiral factor, so its bilinear signs must be
computed; ordinary parity's signs cannot simply be copied.

## 2. An explicit four-component carrier for the same lift

Retain the orthonormal odd normals
\[
n_i=(e_{a_i}-e_{a_i+P})/\sqrt2,\qquad
(a_1,a_2,a_3)=((100),(010),(110)),\quad P=(001),
\]
and the established Euclidean Clifford lift
\[
S_8=c(n_1)c(n_2)c(n_3),\qquad S_8^2=-I,\quad S_8^\dagger=-S_8.
\]
Choose the fixed direction \(t=e_{000}\) and define
\[
\gamma^0=c(t),\qquad \gamma^i=-i c(n_i),\qquad
\chi=c(t)S_8=-i\gamma^0\gamma^1\gamma^2\gamma^3.
\]
They satisfy \(\{\gamma^\mu,\gamma^\nu\}=2\operatorname{diag}(1,-1,-1,-1)^{\mu\nu}I\).
The choice of \(t\) and complex factors is an imposed Lorentzian frame for
this matching, not a derivation of physical time or spacetime signature.

**Sign convention.** Chapter 10 uses
\[
\gamma^0_4=\sigma_x\otimes I_2,\quad
\gamma^i_4=(i\sigma_y)\otimes\sigma_i,\quad
\chi_4=\sigma_z\otimes I_2.
\]
These particular matrices give \(\chi_4=-i\gamma^0_4\gamma^1_4\gamma^2_4\gamma^3_4\).
We retain that sign explicitly. Reversing the chirality convention exchanges
the names of its eigenspaces and the sign assigned to the pseudoscalar coefficient.

The four unused, fixed directions are
\[
v_1=e_P,\quad v_{i+1}=(e_{a_i}+e_{a_i+P})/\sqrt2\quad(i=1,2,3).
\]
Set \(K_1=i c(v_1)c(v_2)\), \(K_2=i c(v_3)c(v_4)\).
They are commuting Hermitian involutions and commute with every physical
\(\gamma^\mu\) and \(S_8\): a product of two spectator generators crosses a
physical generator twice. Thus
\[
\Pi=\tfrac14(I+K_1)(I+K_2)
\]
is an orthogonal invariant projector of complex rank four. All four choices
of signs give orthogonal rank-four projectors summing to \(I_{16}\).
Consequently the restricted algebra has four equivalent Dirac sectors;
this construction by itself does not select one as the physical sector.

Solving all four equations \(\gamma^\mu A=A\gamma^\mu_4\), together with
\(\Pi A=A\), gives a one-dimensional space of intertwiners over
\(\mathbb Q(\zeta_8)\). The [receipt](sage/_out/fricke_dirac_cell_action_2026_09_12.json)
records all entries of one \(16\times4\) solution with \(A^\dagger A=8I_4\).
Hence \(J=A/(2\sqrt2)\) obeys
\[
J^\dagger J=I_4,\quad JJ^\dagger=\Pi,\quad
S_8J=JS_4,\qquad \boxed{S_4=\gamma^0_4\chi_4}.
\]
For the input coordinate order and this spectator sector, the original
eight-dimensional chirality obeys \(\Gamma_8J=-J\chi_4\). Thus the previous
bulk term \(-g\beta_{\rm ch}\Gamma_8\) restricts to \(+g\beta_{\rm ch}\chi_4\).
This sign is retained when matching it to \(-h\chi_4\) below:
\(h=-g\beta_{\rm ch}\). An opposite spectator convention can relabel the sign.

## 3. Kinetic covariance fixes which coefficients change sign

Suppress subscripts on four-component matrices. Let
\(\bar\psi=\psi^\dagger\gamma^0\) and perform
\[
\psi'(t,\mathbf x)=S\psi(t,-\mathbf x).
\]
Since \(\gamma^0S^\dagger\gamma^0=S\), the adjoint is
\(\bar\psi'(t,\mathbf x)=\bar\psi(t,-\mathbf x)S\). Direct multiplication gives
\[
S\gamma^0S=\gamma^0,\qquad S\gamma^iS=-\gamma^i,
\]
so the Dirac kinetic term is invariant under this spatial transformation.
The same calculation gives the bilinear signs:

| Bilinear | Sign under this exchange |
|---|---|
| \(\bar\psi\psi\) | odd |
| \(\bar\psi i\chi\psi\) | even |
| \(\bar\psi\gamma^0\chi\psi=\psi^\dagger\chi\psi\) | odd |

With \(c=1\) and real coefficients of energy dimension, consider
\[
\mathcal L=\bar\psi\bigl(i\hbar\gamma^\mu\partial_\mu
-m_s-i m_p\chi+h\gamma^0\chi\bigr)\psi.
\]
Covariance requires \((m_s,m_p,h)\mapsto(-m_s,m_p,-h)\) at the reflected
point. Fixed nonzero odd backgrounds break the exchange symmetry; covariance
of a family of backgrounds is not invariance of each background.
The axial term specifies a rest-frame bulk background.

The corresponding Hamiltonian is
\[
H(\mathbf p)=\boldsymbol\alpha\cdot\mathbf p
+m_s\gamma^0+i m_p S-h\chi,\qquad \alpha^i=\gamma^0\gamma^i,
\]
and all its coefficient matrices are Hermitian. In particular,
\[
S^\dagger H(\mathbf p;m_s,m_p,h)S
=H(-\mathbf p;-m_s,m_p,-h).
\]
The pseudoscalar term is already allowed by a complex chiral mass of the
kind appearing in Chapter 10's Yukawa action. With \(P_\pm=(I\pm\chi)/2\)
and \(M=m_s+i m_p\),
\[
MP_++M^*P_-=m_s I+i m_p\chi.
\]
The exchange sends \(M\mapsto-M^*\), leaving \(|M|\) unchanged. These are
coefficients relative to the fixed geometric lift and chiral basis. A free
single-species mass phase can be changed by a chiral field redefinition;
its pseudoscalar form alone establishes neither a physical CP phase nor a
preferred time direction. No Yukawa coefficient is calculated here.

## 4. The term that generates the actual exchange

At rest, set \(m_s=h=0\) and \(m_p\ne0\). Then
\[
H_0=i m_p S,\qquad
\boxed{U(t)=e^{-itH_0/\hbar}
=\cos(m_pt/\hbar)I+\sin(m_pt/\hbar)S}.
\]
**Proof.** The even and odd powers in the exponential sum to cosine and
sine because \(S^2=-I\). Therefore
\[
t_{\rm ex}=\frac{\pi\hbar}{2|m_p|},\quad
U(t_{\rm ex})=\operatorname{sgn}(m_p)S,\quad
U(2t_{\rm ex})=-I,\quad U(4t_{\rm ex})=I.
\]
For an initially normalized \(\chi=+1\) spinor,
\[
\Pr(+\to-)=\sin^2(m_pt/\hbar),\qquad
\langle\chi\rangle_t=\cos(2m_pt/\hbar).
\]
The chirality observable has period \(2t_{\rm ex}\); the vector in Hilbert
space returns at \(4t_{\rm ex}\). Its intermediate overall minus sign
requires a phase reference to be observable.

For constant general rest coefficients, write
\[
E^2=m_s^2+m_p^2+h^2,\qquad H_0^2=E^2I.
\]
The square follows because \(\gamma^0,iS,\chi\) anticommute pairwise and
square to \(I\). For \(E>0\),
\[
U(t)=\cos(Et/\hbar)I-i\frac{\sin(Et/\hbar)}E H_0,\qquad
\boxed{\Pr(+\to-)=\frac{m_s^2+m_p^2}{m_s^2+m_p^2+h^2}
\sin^2(Et/\hbar)}.
\]
For \(E=0\), \(H_0=0\) and there is no transition. To prove the probability
formula for every initial vector in the positive chiral sector, compute
\(P_+U^\dagger P_-UP_+\); it is precisely the displayed scalar times \(P_+\).
This is checked as a polynomial matrix identity before substituting the
trigonometric coefficients.

Thus a fixed axial bulk bias limits the flip amplitude. A scalar mass also
flips chirality but rotates about a different matrix. In this three-term,
constant rest Hamiltonian, an exact whole-spinor endpoint proportional to
the original \(S\) requires \(m_s=h=0\): any exponential of \(H_0\) commutes
with \(H_0\), whereas
\[
[H_0,S]=2m_s\chi+2h\gamma^0,
\]
and the two matrices on the right are linearly independent. This necessity
does not exclude driven or multi-pulse mechanisms outside the assumed model.

## 5. What this mechanism does and does not realize

**The time-dependent state matters.** In the pure model, positive and negative
energy projectors are
\(P_E^\pm=(I\pm\operatorname{sgn}(m_p)iS)/2\). They obey
\[
P_E^\pm\chi P_E^\pm=0.
\]
An energy eigenstate is stationary up to phase and has no oscillating
chirality. An initially pure chiral vector in the calculation coherently
uses both energy sectors. Whether such a state is an allowed, occupied cell
mode, or requires a driven many-body description, remains a physical question.
This is not an automatic prediction of a single positive-energy fermion clock.

**The interpolation is in spinor space.** The path \(e^{\theta S_8}\) is
unitary, but is generally outside \(\mathrm{Pin}(8)\). At \(\theta=\pi/4\),
ordinary conjugation sends \(c(t)\) to \(S_8c(t)\), a grade-four element
outside the vector span. The endpoint is the established Pin lift; the path
does not describe an invertible Euclidean coordinate motion continuously
changing orientation. Indeed the determinant of a continuous orthogonal
path starting at the identity cannot become negative.

**The arithmetic field map is still distinct.** The actual
\(W=B_{167}\) fixes all four vertices \(C=\{0,1,2,11\}\) individually:
\(W|_C=I_4\), which is not \(S_4\). Moreover the four-vertex coordinate
space is not invariant under \(B_2\). The new intertwiner acts on Clifford
spinors; it does not turn the rank-two Brandt parity quotient into a spinor
or metric intertwiner.

One conditional enlargement is a spinor at each of the 15 sites, with
\(W\otimes S_4\) acting on the two factors. Writing
\(G=\operatorname{diag}(1/w_i)\) for the Brandt inner product, the exact
identities \(B_2^TG=GB_2\), \(W^TGW=G\), and \([W,B_2]=0\) preserve a
spin-independent graph kinetic factor. This alone does not specify a
directional Dirac hopping action, implement a dynamical site permutation,
or reproduce the existing Grassmann determinant: replacing a scalar kernel
\(K\) by \(K\otimes I_4\) changes its determinant to \((\det K)^4\).
Thus this enlargement cannot silently retain the scalar determinant's mass
predictions. Neither this enlargement nor a physical mode selection is
asserted as established here.

The subsequent [phase match](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md)
already extracts \(m_s=0\), \(m_p=a\lambda\), \(h=-\omega\) in each
channel of the centered active operator, with
\(\lambda\in\{\varphi,-\varphi^{-1}\}\). The
[chemical-action match](FRICKE_CHEMICAL_ACTION_MATCH_2026-09-12.md) also fixes
\(h=\hbar\dot\alpha\) for the stated moving-frame convention. Chapter 4
supplies a coherent two-shell state and specified neighbour transport models.
Their identification with this occupied spinor sector is a separate comparison;
their existence is not an unanswered question. The phase-rate/Kerr identification
is already explicitly conditional in Chapter 4. See the
[question/source audit](FRICKE_QUESTION_SOURCE_AUDIT_2026-09-12.md).

## 6. Reproducible verification

[The Sage script](sage/fricke_dirac_cell_action_2026_09_12.sage) performs
**37 exact checks** over \(\mathbb Q(\zeta_8)\) and polynomial rings, including
the explicit intertwiner, adjoint and background signs, transition formula,
energy projectors and arithmetic carrier controls. The
[JSON receipt](sage/_out/fricke_dirac_cell_action_2026_09_12.json) records
the source hash, input receipt hash and intertwiner. The exponential and
physical interpretation have the hypotheses stated above; finite checks
are not evidence that a Kerr spacetime realizes those hypotheses.
