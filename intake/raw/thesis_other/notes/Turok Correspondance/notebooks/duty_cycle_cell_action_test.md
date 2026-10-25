# Attempt to derive the duty cycle from the existing cell action

2026-09-08. Direct follow-up to Tom Blackburn's request to derive the phase measure and exchange gate, rather than inserting a duty fraction equal to alpha.

## Result

There is a concrete phase-matching construction: a relative-phase interaction can coexist with an exactly free common phase. This avoids confusing a gate between matter and the lattice resonance with a potential that pins the absolute phase and destroys its protection. However, the existing action does not select the required exchange-window width. The actual level-167 stationary measure also excludes a simple binary site-selection gate as the source of the leading duty fraction.

The [Sage test](duty_cycle_cell_action_test.sage) passes 25 checks, using the actual Brandt matrix and exact symbolic or rational arithmetic. Its [JSON receipt](_out/duty_cycle_cell_action_test.json) includes the source hash, stationary weights and scope. The few printed decimal values are target-width diagnostics, not derived predictions.

## 1. Start from the supplied operators, not a 137-state clock

The source actions are Chapter 5 §5.5.8's closure Landau potential, Chapter 10 §10.1.1b's radial Grassmann determinant representation, and the phase action in the [thesis-relation report](../../../OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md), §5.13. Receipts 177 and 179 already distinguish absolute-phase anisotropy from Ward-preserving geometric deformation. None of these supplies an electron-photon exchange projector.

For the actual $B=B_2(167)$, let $M$ be the reversible diagonal metric and $H=3I-B$. With $c_{ij}=M_iB_{ij}$, the exact identity

$$
\psi^\dagger MH\psi=\sum_{i<j}c_{ij}|\psi_i-\psi_j|^2
$$

holds over the 19 distinct off-diagonal pairs. Self-loops cancel from $H$'s Dirichlet form. These are Brandt graph edges, not the 24 struts of the geometric cuboctahedron.

Writing commuting amplitudes as $\psi_i=\rho_i e^{i\theta_i}$ gives the phase-dependent term on each edge,

$$
2c_{ij}\rho_i\rho_j\,[1-\cos(\theta_i-\theta_j)].
$$

This is an algebraic complex-amplitude realization of the hopping form. It does not turn the Grassmann auxiliary variables into classical rotor phases, identify an electron state, or replace the separate $H^2$ kinetic candidate. Those physical identifications remain additional steps.

## 2. Relative phase can be selected without pinning the common phase

For two coherent fixed-amplitude regions, summing their crossing edges gives the candidate interaction

$$
V_{\rm rel}=\kappa[1-\cos(\theta_e-\theta_\gamma)],
\qquad
\kappa=2\sum_{i\in e,\,j\in\gamma}c_{ij}\rho_i\rho_j.
$$

Here $e$ and $\gamma$ label proposed matter and resonance regions, not states already identified by the calculation. The action is invariant under a common phase shift. Its stiffness at alignment is

$$
K=\kappa\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

With positive inertias $I_e,I_\gamma$, the two squared frequencies are

$$
0,\qquad \kappa\left(I_e^{-1}+I_\gamma^{-1}\right).
$$

Thus a relative alignment mode does not require lifting the common zero mode. This is a useful route for Tom's phase-matching picture. It is not a derivation of a photon polarization or of the physical value of the interaction.

The equilibrium common phase has a uniform Haar factor. That does not make the relative phase uniformly distributed: at positive temperature a relative cosine potential gives a weight proportional to $\exp[\kappa\cos\Delta/(k_BT)]$, where $\Delta=\theta_e-\theta_\gamma$. Uniform relative sampling is the uncoupled limit or an additional preparation/dynamical assumption. In particular, the stationary phase measure need not be the fraction of physical time spent in a window during driven motion.

## 3. The supplied phase dependence does not fix a narrow window

Under uniform relative-phase sampling, a gate $|\Delta|<\epsilon$ has duty $D=\epsilon/\pi$. The existing candidate rate partition from receipt 177, $(1+\cos\Delta)/2$, averages to $1/2$, not $1/137$.

An energy-threshold gate $V_{\rm rel}<E_c$ would instead require, in this uniform sampling limit,

$$
D=\frac1\pi\arccos\left(1-\frac{E_c}{\kappa}\right),
\qquad 0\le E_c\le2\kappa.
$$

To obtain the target backbone $D=1/137$, it would need

$$
\frac{E_c}{\kappa}=1-\cos(\pi/137)\approx0.0002629115.
$$

This is the ratio the target would demand, not an output of the cell action. The Landau potential is phase-independent, and the radial determinant action depends on its modulus variable rather than this relative angle. Neither supplies $E_c$, a relative-phase occupation law, or the identification of the outgoing state. A threshold alone also gives a binary kinematic gate, not a physical scattering amplitude.

## 4. Two exact controls on the actual Brandt module

**The natural site weights are wrong for a one-site duty gate.** The normalized stationary measure has weights $3/83$ and $2/83$ on the two special sites, and $6/83$ on each of the remaining thirteen sites. Any nonempty binary site-selection gate therefore has probability at least $2/83>1/137$ in this measure. This rules out that particular direct interpretation. It does not rule out a phase/path gate, a different prepared state, or a derived non-diagonal observable.

**Pure reversible metric deformation does not provide the finite exchange vertex.** If an edge-weight tangent $D$ obeys $D\mathbf1=0$ and remains $M$-self-adjoint, then the weighted constant-mode projector $P_0$ satisfies

$$
DP_0=P_0D=0.
$$

The test verifies this for every off-diagonal edge of the actual matrix. It also checks $(HD+DH)\mathbf1=0$, the corresponding first variation of the squared kernel. Thus these deformations alone have zero matrix elements between the finite Ward state and its orthogonal complement. This is not a prohibition on electromagnetic interactions: physical propagating photons, derivative couplings and additional charged fields are not represented by this finite test.

## Next physical input

The missing object is now specific: a defect-resonance interaction with identified incoming and outgoing states, whose matrix element or physical linewidth selects an acceptance window, together with its relative-phase occupation law. The earlier [reversible gate audit](duty_cycle_phase_gate_audit.md) shows how an independently justified duty fraction can yield a square-root exchange amplitude. This attempt does not derive that fraction, and it does not derive the full resolvent-corrected alpha from a duty cycle.

No letter or thesis claims are promoted by this receipt. The proposed gates and physical field identifications remain open; the matrix, symmetry and measure controls above are the checked results.
