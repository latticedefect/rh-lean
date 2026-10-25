# The vacuum duty cycle: what phase-gated exchange actually gives

2026-09-08. Follow-up to Tom Blackburn's interpretation of the electron as a confined excitation that couples intermittently to the common electromagnetic lattice resonance.

## Start with the existing thesis

Chapter 5 §5.5.8 explicitly proposes a narrow phase window in which the matter excitation exchanges a photon with the vacuum. Chapter 6 §§6.3.3 and 6.6.2 interpret the inverse coupling as a cavity count and the coupling as coherent leakage. This is existing material, not a new interpretation introduced by this audit.

The dedicated [Chapter 6 receipt 11](../../../06_alpha/sage/11_duty_cycle_flip_algebra.sage) was rerun successfully. It verifies the matrix-based backbone $N_{B_6}-b=144-7=137$ and the cross-level comparison $137,156,173$ at the electron, muon and tau levels. Its intended interpretation is one common vacuum coupling, not a beat between primes 167 and 197. Those checks do not by themselves prove generation-universal physical charge.

## A normalized and reversible gate model

Assume $N$ orthogonal internal phase labels, uniformly occupied in a pure state, and one open phase:

$$
|u\rangle=N^{-1/2}\sum_{j=0}^{N-1}|j\rangle,
\qquad G=|0\rangle\langle0|.
$$

An exchange flag distinguishes the two excitation channels. A reversible conditional exchange is

$$
U=(I-G)\otimes I+G\otimes\sigma_x,
\qquad U^\dagger U=I,
\qquad U^2=I.
$$

Starting in $|u,0\rangle$, the amplitude for ending in the open phase with the exchange flag set is

$$
\langle0,1|U|u,0\rangle=\frac1{\sqrt N},
\qquad P(\text{exchange})=\frac1N.
$$

Thus a phase-occupation duty fraction $D=1/N$ can give an exchange amplitude $\sqrt D$. For $N=137$, this has the proposed leading $\sqrt\alpha$ scaling. This is a conditional mechanism, not a derivation of $N$ or of the QED vertex. The flag model establishes norm preservation and reversibility; it does not establish the energy and momentum balance of physical photon emission or absorption.

The final internal state matters. If it must return coherently to the original uniform state, then

$$
\langle u,1|U|u,0\rangle=\frac1N,
\qquad P(u,1)=\frac1{N^2}.
$$

Summing over all orthogonal final internal states restores the inclusive probability $1/N$. The two expressions describe different final-state questions, not inconsistent normalizations. For a gate open on $m$ labels, the inclusive weight is $D=m/N$, while coherent return has weight $D^2$; the remaining final-state weight is $D(1-D)$. Replacing the full conditional exchange with a rotation of angle $\theta$ introduces an additional factor $\sin\theta$ in the exchange amplitude. Full transfer during an open window is therefore an assumption that the cell interaction must justify.

## What the arithmetic still has to supply

1. **The actual phase space and measure.** The fifteen Brandt states are not automatically 137 orthogonal clock states. The framework walk invariant must be connected to a normalized phase or path ensemble, together with an emission/absorption gate. A nonuniform occupation changes the gate probability.
2. **Which event is counted.** Retaining 137 channels out of 144 gives $137/144$, not $1/137$. One open channel among 137 equally weighted surviving channels gives the desired inverse, but that gate and weighting must be derived. The subtraction of the discriminant magnitude seven does not itself identify seven excluded microscopic states.
3. **Why this is a temporal duty cycle.** The gate model computes phase-occupation weight. Identifying it with the fraction of physical time spent open requires an evolution and its occupation measure. A constant-speed phase sampling law would be an extra assumption, not a result of the count.
4. **Which outgoing state the photon couples to.** The $\sqrt D$ versus $D$ amplitude distinction above makes the physical final-state map essential. An arbitrary rank-one projector is not yet the electron-photon interaction.
5. **The full coupling correction.** $N=137$ supplies only the backbone. The resolvent and vacuum correction must modify a derived measure or matrix element if the duty-cycle account is to reproduce the full proposed coupling, rather than assigning a noninteger number of equally weighted phases.

There are two useful controls against promoting notation to a mechanism. Since $B\mathbf1=3\mathbf1$, the positive kernel $B/\beta$ has row sum $3/\beta$, not $1/\beta$. Row normalization gives $B/3$ and removes $\beta$; completing it with an absorbing state instead gives absorption weight $1-3/\beta$. The factors $\beta^{-k}$ in the resolvent expansion therefore do not, without a specified event model, establish a photon duty probability.

Also, receipt 11's printed statement that a prime cannot be a clock period is too strong: $\operatorname{lcm}(1,137)=137$. Its checked periods $12,30,24$ have least common multiple 120, which excludes a 137-cycle coincidence for those particular clocks, not for every clock model. The current audit records this limitation without silently editing the earlier receipt.

## Result and next calculation

The subsequent [cell-action test](duty_cycle_cell_action_test.md) carries out the next step on the actual Brandt module. It finds a common-phase-preserving relative interaction, but no selected narrow window, and rules out a simple site-selection gate in the stationary measure.

The duty-cycle interpretation can produce the requested square-root exchange amplitude in a normalized, reversible model. The existing level-167 arithmetic supplies a candidate denominator, but the correspondence between its walk invariant and the gate's occupied phase space remains open. The next calculation is to obtain the phase measure and interaction projector from the existing cell/defect action, then evaluate its physical outgoing-state matrix element. It should not begin by postulating a 137-state clock or an opening fraction equal to the desired coupling.

The accompanying [Python audit](duty_cycle_phase_gate_audit.py) passes 29 exact checks using integers and rational numbers, including nonuniform-occupation, partial-exchange and coherent-return controls. The [JSON receipt](_out/duty_cycle_phase_gate_audit.json) records its assumptions and source hash. These are finite conditional calculations, not a full QED derivation or a new Lean formalization.
