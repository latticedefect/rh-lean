# V119 discovery checkpoint

The proposed extension of V118's linear-shell compression to the quadratic
signed gate fails its required order test. A separate logarithmic-energy
candidate also fails to preserve the actual clock at the scale matching the
half-logarithmic budget. Neither outcome proves the signed RH bound.

## Original-weight quadratic order: Lean

`SignedCompressionGate.lean` imports the existing actual gate weight, including
von Mangoldt, n^(-1/2), taper and original height. The cutoff is exactly3: the
prime2 term is positive before the cosine, the n=3 endpoint has zero taper,
and the finite sum includes every integer/prime power in its range.

`quadratic_mixture_gate_defect` proves that mixture-of-squares minus
square-of-mixture, after those exact weights, is precisely the weighted
variance correction. `quadratic_mixture_order_reverses` proves that any positive
variance at2 makes this correction take both signs at heights beyond EVERY
prescribed real threshold. The heights are exact multiples of2pi/log2 and
odd shifts by pi/log2, not sampled signs.

Thus a pointwise unsigned Jensen order does not produce an eventually ordered
signed gate. This is an actual-weight obstruction. It is not a counterexample
to the logarithmic gate bound, nor proof that a finite harmonic block has
nonvanishing weight in the actual high-height clock. The V113 actual-shell
block identification and the linear T_n versus quadratic D_n distinction
remain explicit. The module proves unbounded heights; it does not separately
formalize membership in every stated polylogarithmic cutoff domain.

The companion's exact positive prime2 variance is linked by
`companionVarianceAtTwo_pos`, using V118's displayed quadratic equation and
root interval premise. No actual shell interpretation is smuggled into that
finite algebra implication.

## Bounded growing-degree test: exact external, inconclusive

The original-table computation was extended only to degrees42 through56,
using the V113 root-moment basis method and the complete cached norm1,2,3
shells. Degrees/dimensions were42/7,44/10,46/8,48/13,50/12,52/14,54/15,56/20.
Every A2,A3 commutator was zero modulo65537, and two fresh null-vector checks
passed per degree. The script verifies cached membership, distinctness,
norm/count data and records hashes of both inherited scripts, original table
parser, actual Lean table and shell cache. Modular products remain safely
inside int64 bounds.

These finite zeros do not prove rational or all-degree commutation, do not
establish positive compression beyond degree32, and do not control the angular
range proportional to the actual height. No further scan was run. The
invariant-ring dimension and closure statements remain inherited paper inputs.
Files: `growing_blocks.py/json/log`.

## Independent energy candidate: useful scale obstruction, paper status

`REGULARIZED_ENERGY.md` records the softened actual four-plane phase with its
original factor1/8 and a normalization preserving its maximum. Its phase
energy has leading coefficient(3/4)log(1/epsilon). The exact one-coordinate
marginal integral is fully proved in `RegularizedMarginal.lean`.

For epsilon=t^(-gamma), matching (1/2)log t requires gamma=2/3. The paper
argument proves this scale makes the softened and actual clocks asymptotically
orthogonal. It includes a uniform t-dependent Taylor remainder on U_j>=eta,
the bad-set mass bound12eta, and a monotone-slice pushforward/Riemann--Lebesgue
argument. Among the analyzed scales gamma>1/2, faithful power-scale approximation
requires gamma>1, whose energy coefficient exceeds3/4. No statement for
0<gamma<=1/2 is proved in this checkpoint. No sampled overlap or statistical proof
is used.

This excludes only the proposed softening/direct-state-replacement route at
unit comparison coefficient. An energy-to-original-gate inequality is also
still missing; none is assumed. Different signed forms or a genuine geometric
comparison remain possible and would need an independent arithmetic proof.
Files: `REGULARIZED_ENERGY.md`, `regularized_energy.py/json/log`.

## Verification and next research decision

The two Lean modules compile cleanly with default limits. Their13 public
printed theorem audits use only propext, Classical.choice and Quot.sound.
Root performs fresh integration and independent review before release.
From V119:

    sh check.sh SignedCompressionGate RegularizedMarginal
    python3 discovery/growing_blocks.py
    python3 discovery/regularized_energy.py

Searches reused V110-V118 and relevant historical scalar prime-power/recurrence
screens. V118's positive-mixture algebra was not recomputed or renamed new.
No classical-RH web survey was used.

The next signed mechanism needs both a legitimate treatment of the actual
height-dependent state and an estimate of the original signed readout. Linear
compression, unsigned variance order, and lowering a surrogate state's energy
are now specifically insufficient. There is no surviving independent signed
upper estimate in this checkpoint. The regularization asymptotics remain a
paper proof requiring full intended-object Lean formalization if pursued.
