# V184 actual composite sphere cross-gradient sublevel law

**Lean candidate: author build and exhaustive audit pass; independent review pending.**

The coherent unit is `CompositeSphereSublevel.lean` with its inseparable
`CompositeChart.lean` bridge. Its endpoint is
`DesertOctavian.V184.actual_composite_sphere_small_gradient`:

    ∃ K > 0, ∀ n ≥ 1, ∀ m ≥ 1,
      ∀ b : ShellIndex m, ∀ i j : ShellIndex n,
        ¬ V158.outerProfileMatch n hn m hm b i j → ∀ ε > 0,
          sphereMeasure.real {y : ClockSphere |
            ‖V181.compositeCrossGradientVector
              (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val‖ ≤ ε}
          ≤ K * ((m:ℝ)^8 * (n:ℝ)^8 * ε)^(1/3840:ℝ).

K is absolute: its existential quantifier precedes all shell, index and
threshold quantifiers. The set is stated directly in terms of the unchanged
V181 vector and original `sphereMeasure`; it is not replaced by a scalar
surrogate or a newly defined measure. The only nonmatch premise is the exact,
independently defined whole-sphere V158 relation. No sampled test, supplied
coefficient gap, tangent interpretation or evaluated P,Q nonzero premise occurs.

The chart numerator is independently defined by applying the generic signed
stereographic substitution to each unchanged V181 polynomial component. Its
evaluation is exactly the fifteenth power of the positive chart denominator
times the corresponding actual vector component. Homogeneous degree fifteen
therefore gives total degree at most thirty. V183 supplies the coefficient gap

    (6^16 * (12^4*m*n)^8)^(-1)
      = (6^16*12^32)^(-1) * m^(-8) * n^(-8).

This equality is proved algebraically in Lean, not inferred from numerical
samples. The fixed homogeneous-degree-fifteen reconstruction transfers the
gap to a chart coefficient with constant

    compositeChartCoefficientConstant
      = (6^16*12^32)^(-1) / (stereoReconstructionMass + 1) > 0.

The same component and coefficient work for both s=1 and s=-1, using odd
homogeneity and absolute value. The proof retains the actual b twice,
physical k/12, literal return-after-outer order and both inverse norm factors
through the frozen V180/V181/V183 definitions. It invokes the composite V183
gap, never the old single-pair gap or old sphere endpoint.

`compositeChartGradientSublevel` and `compositeSphereGradientSublevel` are
independently defined using the actual vector norm. Polynomial evaluation
proves continuity; the sphere set and both signed chart sets are measurable.
The exact `chartSpherePreimage_compositeGradientSublevel` equality links them.
On the coordinate cube, the existing generic denominator estimate is at most
8, and each component is at most the vector norm. Thus a vector sublevel set
is contained in a degree-thirty scalar sublevel set at threshold 8^15 ε.
The generic seven-variable bound and a proved threshold/gap factorization
give the chart estimate. The original two-chart sphere comparison, finite
cube volumes and `ENNReal.toReal` identities then give the displayed endpoint.

The numbers have explicit provenance. The degree-eight input and composite
profiles give cross-gradient degree 8+7=15. Quadratic stereographic numerators
give the bound 2*15=30. Seven chart coordinates and the generic induction
exponent 1/(d*2^dimension) yield 1/(30*2^7)=1/3840. The m^8 n^8 loss comes
from V183's actual arithmetic denominator. These are conservative bounds
derived by this proof. No optimality or intrinsic significance is claimed;
1/3840 is an estimate's exponent, not a new root level, subdimension or count
of states.

The fresh default-limit build compiles ten targets at their original source
paths: V177, V179, V180, V181, V182, both V183 modules, both V184 modules and
Audit. The checker verifies all 251 unchanged upstream source, object and
log identities, every immutable INPUTS pin, prior released-source identities,
the pinned Lean executable/version and dependency Git heads. NEXT_TASK's
saved hash remains historical selection evidence rather than a compiler input.
The Docker route is offline, pins the image by SHA-256, mounts sources read-only
and permits writes only to the fresh output directory. No resource limits are
raised.

The exhaustive audit selects constants by their defining module, without a
namespace filter, and records the defining module as well as the complete
transitive axiom set. It includes generated and private constants. There are 40 constants: 18
source-public, no source-private, and 22 generated. CompositeChart contributes
11 and CompositeSphereSublevel contributes 29. Only
`propext`, `Classical.choice` and `Quot.sound` occur. Exact declaration counts,
source/log/build hashes, commands and tool identities are retained in
`evidence/`; `FREEZE.json` covers the final author packet. There are no admitted
facts, custom axioms or native proof shortcuts.

This polynomial-vector sublevel law does not identify a tangent phase gradient
or discharge V181's evaluated nonzero premises. It makes no AE, oscillatory,
uniform-transfer, height, baseline-sign, independent signed-bound or RH claim.
The existing actual-height connection and three separate RH obligations keep
their prior status. A fresh nonauthor review, root integration, focused commit
and verified normal push are required before any successor.
