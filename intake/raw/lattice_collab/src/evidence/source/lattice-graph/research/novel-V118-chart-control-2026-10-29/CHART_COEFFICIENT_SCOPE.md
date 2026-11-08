# V118 chart coefficient control

`ChartCoefficientControl.lean` proves the full actual chart-coefficient target.
The final local `sh check.sh ChartCoefficientControl` build uses immutable
V117/V116/V115 imports, default Lean limits, and no proof admissions or custom
axioms. Ten terminal axiom reports are saved in `chart_coefficient_check.log`;
the release's fresh build and comprehensive audit remain root-owned.

The main endpoint is `actual_chart_coefficient_separation`, in namespace
`DesertOctavian`. With the absolute positive constant

    c = (6^16 * 12^16)^(-1) / (stereoReconstructionMass + 1),

for every n≥1 and every pair k,l from the actual complete norm-n shell whose
original profiles do not collide, there exist one component i and one
seven-variable coefficient index e such that

    c*n^(-8) ≤ |coeff_e(clockCrossGradientStereoNumerator n k l i s)|

for **every** real s with s²=1. The same i and e serve both signs. Degree≤30
and the actual sphere/profile evaluation identities are immutable V117 inputs.
`chartCoefficientConstant_pos` proves c>0. No numerical matrix inversion or
sampled sphere evaluation enters this proof.

## Why the fixed constant exists

The module proves injectivity of the plus-chart linear map on degree15
homogeneous polynomials. A vanishing plus-chart numerator also gives a
vanishing minus-chart numerator by oddness. V117's actual two-hemisphere
coverage then gives vanishing on the existing unit sphere, and homogeneous
radial scaling gives vanishing at every real vector, including zero.
Polynomial extensionality completes injectivity.

An injective linear map over the real field has a linear left inverse; the
module invokes Mathlib's proved vector-space theorem for this fact. This
left inverse is fixed once for all degree15 homogeneous polynomials. It is
not a shell-dependent choice and is not assumed to satisfy a norm bound.

The quantitative bound is then proved directly. Every degree≤30 numerator
has support inside the finite exponent box `0≤e_j≤30`. The sum, over this
fixed box, of the coefficient masses of the reconstructed monomials is
`stereoReconstructionMass`. Each reconstructed monomial is an ordinary finite
polynomial. Hence the sum is a finite nonnegative real number. Expanding an
arbitrary numerator in monomials and applying the triangle inequality bounds
every reconstructed coefficient by this mass times a common numerator
coefficient bound. The extra `+1` yields a strictly positive denominator and
a direct contradiction if every numerator coefficient were too small.

Finally the already-proved actual orthonormal gap is passed through this
bound. Oddness identifies minus-chart coefficients with negatives of the
plus-chart coefficients, retaining their absolute values.

## Remaining boundary

This completes quantitative coefficient separation after stereographic
substitution. It does not compare the actual probability-sphere measure with
ordinary chart volume. The seven-variable degree30 box sublevel estimate is
already available from V116, but its final sphere-measure application is still
separate. No logarithmic phase derivative, cutoff extension, integration by
parts, oscillatory decay, uniform return approximation, signed gate upper
bound, or implication to RH is proved by this module.
