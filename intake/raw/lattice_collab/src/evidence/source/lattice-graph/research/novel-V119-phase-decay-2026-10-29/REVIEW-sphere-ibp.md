# Independent review: coordinate-rotation integration by parts

Reviewer: `/root/desert_norm_transfer`, independent of the author of
`SphereRotations.lean` and `SphereIntegration.lean`. Reviewed both source files
at the locally clean checkpoint. No semantic correction is needed. Root's
fresh build, full axiom audit and manifest remain the release evidence.

`coordinateRotation i j hij t` is an actual real linear isometry of the
existing orthonormal `ClockEuclidean`. The assumption `i≠j` is present wherever
norm preservation, inverse rotation, measure invariance or integration by
parts needs it. The underlying coordinate formula and its derivative may also
be stated at i=j, but the measure-theoretic endpoints do not apply there.
The generator has entries `(-x_j,x_i)` in coordinates `(i,j)`, agreeing with
the derivative of the stated rotation matrix. No weighted original-coordinate
metric is substituted here.

`integral_rotationDeriv_eq_zero` is derived from the existing probability
sphere's rotation invariance, not assumed. The ambient C1 premise supplies a
continuous Fréchet derivative. Its evaluation along the rotation generator
is continuous jointly on `[-1,1]×ClockSphere`, which is compact. The proof
therefore obtains a finite uniform derivative bound on this product and uses
it as an integrable constant for differentiation under the integral. All
pointwise derivative, measurability and integrability premises of that
Mathlib theorem are supplied. The parameter integral is constant by the
proved measure-preserving sphere rotation; uniqueness of derivatives yields
zero for the integral of the generator derivative.

The product rule is the ordinary real Fréchet derivative rule for
complex-valued functions. Both product terms in the final integral are
integrable because they are continuous on the compact sphere. Consequently
`sphere_rotation_integration_by_parts` has the correct sign:

    integral f*(Jg) = - integral (Jf)*g.

This is an exact unconditional IBP identity under its explicitly stated
ambient C1 hypotheses. Applying it to a logarithmic phase requires actual
smooth zero extensions/localization, which the separate phase/cutoff modules
supply only at their recorded scope. These rotation modules alone do not
bound the resulting derivative terms uniformly in shell or cutoff, and do
not prove pair-overlap decay, a signed arithmetic upper bound, or RH.
