# V119 smooth rotation coefficients with the actual oscillation

`EscapeOscillation.lean` extends the frozen phase chain in a new consumer.
For the actual globally smooth escape field V_epsilon it defines

    a_ij(v) = (v_i V_epsilon(v)_j - v_j V_epsilon(v)_i)/2,
    f_ij(v) = a_ij(v) exp(i*t*psi(v)).

`escapeRotationCoefficient_contDiff` proves a_ij globally C∞. For actual
complete-shell pairs, epsilon>0 and every real t,
`escapeOscillation_contDiff` proves f_ij globally C∞, including across clock
profile zero sets. The proof uses the actual cutoff's local vanishing there.

For q_k(v),q_l(v) nonzero, `escapeOscillation_fderiv` proves the actual ambient
Fréchet directional derivative

    D f_ij(v)[w] = exp(i*t*psi(v))
      * (D a_ij(v)[w] + i*t*a_ij(v)*D psi(v)[w]).

The final phase term is the previously verified `clockPairPhaseDifferential`,
with the literal conjugate-k-times-l orientation. The amplitude derivative is
Lean's actual Fréchet derivative, not a formal placeholder supplied as a
hypothesis. At either profile zero the module proves local zero behavior of
both a_ij and f_ij and zero for their full Fréchet derivatives. The generic
local-zero theorems are stated whenever F(v)=0, which is stronger than the
actual profile-zero case.

The local build uses unchanged default limits. Seven terminal transitive
axiom reports in `escape_oscillation_check.log` contain only `propext`,
`Classical.choice`, and `Quot.sound`. Root owns the fresh comprehensive build
and release audit. No prior frozen file was changed.

This module supplies smooth functions and exact derivatives for the rotation
IBP assembly. It does not estimate the amplitude derivative uniformly in shell
or epsilon, prove the final oscillatory cost bound, or prove pair decay,
weighted transfer, a signed arithmetic bound or RH.
