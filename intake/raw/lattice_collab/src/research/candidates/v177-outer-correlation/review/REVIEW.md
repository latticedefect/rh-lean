# V177 independent review — PASS at correlation-only scope

Reviewer: `/root/v177_transport_review`, not the author. Reviewed frozen input
manifest SHA-256 `26b8b7de802f5f3882c47c166c65dcd147eed6aca6d284428124abbfd802a284`;
all 11 input identities match. The mathematical source is unchanged at
`2a54f3cd948f6a2b30610f035dac451dd6f0cd0e33fc9c8aa3595053ccf3139b`.
The audit source is unchanged at
`b3eda734f8c9a3493ff0a88b33f13a5a21e3fffae6555e49c4e5e719ad310808`.

`outerCorrelation` is independently defined by the literal sphere integral,
with conjugation on the unchanged input clock and the other clock evaluated at
`R_j (R_i (A_b y))`. It is not defined through the desired reduction.
For every natural `n,m ≥ 1`, every actual `b : ShellIndex m`, every ordered
`i,j : ShellIndex n`, and every real height `t`, the companion integrand is
measurable, has norm one at every sphere input, and is integrable. Norm one is
claimed for the integrand, not for the resulting integral.

The actual measure is normalized Euclidean sphere measure from
`SphereMeasure.lean`; it is a probability measure. `ShellIndex` ranges over the
complete original shell, whose membership is `IsOctavian k` together with
`normZ k = 144*n`. `PhysicalLifts.lean` defines `physicalVec k = k/12` and proves
its normalized rotation agrees with the stored-coordinate rotation.
`unweigh_shellRotation` in `NaturalReturn.lean` and `V158.shellMap_physical` retain that
physical interpretation. No representative, quotient, primitivity restriction,
or octavian reassociation is substituted.

`originalMap_measurePreserving` proves both literal orders by composition of
the already-proved actual shell rotations. For `true`, the original map is
`R_z ∘ R_x` and the insertion is `R_z ∘ H ∘ R_x`; the outer factor is
`A_z = R_z ∘ H ∘ R_z⁻¹`. For `false`, the original map is `R_x ∘ R_z`,
the insertion is `R_x ∘ H ∘ R_z`, and the outer factor is
`A_x = R_x ∘ H ∘ R_x⁻¹`. The two final theorems apply actual measure-preserving
change of variables and V158's separately proved insertion factorizations.
Thus the plus correlation reduces to outer shell three and the minus
correlation to outer shell two. The removed inner index remains universally
quantified. The external history sign and subsequent sum multiplicities are
not cancelled or altered by this unit.

The clock is the original total `sphereClock`, with phase
`exp(I * (-(t/8) * log(sphereFieldNorm y)))`. Both its arguments use the same
arbitrary real `t`; zero field-norm inputs remain included through total real
logarithm. No transformed-input nonvanishing or norm-ratio identification is
assumed. Positivity of shell indices is the only new theorem premise;
measurability, norm bounds, map preservation and factorization all have proved
suppliers. There is no hidden quantitative estimate, profile match or collision
classification hypothesis.

The fresh independent command was:

```sh
python3 research/candidates/v177-outer-correlation/check.py --output .build/v177-review --upstream .build/source-rebuild-final-2026-10-31 --docker
```

It exited zero in the exact offline pinned image, using Lean 4.28.0 commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b` and the locked dependencies. The
checker verifies actual source bytes, full modern object-directory membership,
251 upstream source/object/log identities, baseline inventory/lock hashes,
toolchain identity and clean tracked dependency revisions before compiling.
This reuses the unchanged fresh baseline rather than merely trusting available
objects or repeating the whole baseline build. Both candidate objects and both
logs are byte-identical to the corrected author run. The mathematical log is
empty, with no warnings. No raised proof limits or native proof shortcuts occur.

The compiled audit enumerates `env.constants` by `getModuleIdxFor?` and
`env.header.moduleNames`, then calls `Lean.collectAxioms` for every selected
constant. It does not rely on namespace spelling or a source declaration scan.
Fresh output covers all 16 constants: nine public declarations and seven
generated declarations, including `DesertOctavian.V176.correlation.eq_1`,
which Lean assigns to the importing `OuterCorrelation` module. There are no
source-private declarations. Every transitive axiom set is a subset of
`propext`, `Classical.choice`, `Quot.sound`. `VALIDATION.json` records the exact
declarations, supplier identities, comparisons and retained evidence hashes.

The first checker rejected the assigned reviewer directory. The author repaired
only the output-path gate and upstream default, reran, and refroze. The fresh
run above verifies that correction; both Lean sources stayed identical.
The default `.build/proofs` now matches the portable builder, whose result
schema is compatible with the checker. Native execution was not performed on
this host without Lake; that limitation is explicitly retained in the author
record. The Docker route is independently reproduced.

This PASS closes only the actual outer-correlation reduction. Complete and
complementary outer averages, their original denominator and multiplicities,
the composite log/polynomial/cross-gradient bridge, quantitative height control,
zero-frequency atom classification, baseline sign, independent signed reader
control, uniform transfer and the exact RH implication remain open. Root must
register this bounded result and make the required focused commit before the
next proof unit starts. The reviewer made no Git mutation or successor proof.
