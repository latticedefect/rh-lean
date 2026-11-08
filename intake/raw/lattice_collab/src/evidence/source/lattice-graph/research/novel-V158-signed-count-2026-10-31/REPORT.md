# V158 — complete signed coefficient/count bridge

31 October 2026. **Independently Lean verified.** The complete signed coefficient
equals the exact outer-count difference for every positive shell. This formalizes the known V131/V132 paper
reduction over the project's actual objects. It is not a new quantitative law.

For every positive return shell n, the independently defined full coefficient
on `Bool × ShellIndex 2 × ShellIndex 3`, with all ordered i,j∈ShellIndex n, is

    a_n = (r₂ r₃ r_n L_n)⁻¹ Σ_(h,i,j) sign(h)
            1_[Q∘R_j∘R_i∘V_h = Q∘W_h]
        = (r_n L_n)⁻¹ [(1/r₃) Σ_(b∈S₃) C_n(b)
                       − (1/r₂) Σ_(b∈S₂) C_n(b)],
    C_n(b) = Σ_(i,j∈S_n) 1_[Q∘R_j∘R_i∘A_b = Q],
    A_b = R_b∘H∘R_b⁻¹.

Here Q is `sphereFieldNorm`, R is the actual normalized physical shell rotation,
H is `unitISphere`, r_n is the complete shell cardinality, and L_n is the
original `collisionNormalization`. The endpoint maps retain their literal order:
W_+=R_z R_x, V_+=R_z H R_x; W_−=R_x R_z, V_−=R_x H R_z. Every profile equality
quantifies over **all sphere inputs**. No polynomial sampling or numeric counts
enter the proof.

The positive predicate loses dependence on the inner shell-two index, while
the negative predicate loses dependence on the inner shell-three index. The
finite sums retain the corresponding multiplicities r₂ and r₃, producing the
displayed averages. The original history type remains intact. There is exactly
one inverse return-shell cardinality r_n, not an additional pair average.

For every positive outer shell m and return shell n, the exact lookup is also
proved:

    Q∘R_j∘R_i∘A_b = Q  ↔  Q∘R_j = Q∘A_b⁻¹∘R_bar(i).

`bar(i)` is the actual conjugate-shell index. The proof reuses the existing
inverse-rotation theorem. It uses ordinary composition of homeomorphisms, with
A_b⁻¹ applied after R_bar(i); it never reassociates an octavian product.

| Endpoint | Source |
| --- | --- |
| Actual maps, physical coordinate bridge and inverse | [HistoryMaps.lean](formalization/HistoryMaps.lean): `shellMap_physical`, `shellMap_inverse` |
| Complete plus/minus inner elimination | `fullProfileMatch_pos`, `fullProfileMatch_neg` |
| Literal all-shell lookup | `outerProfileMatch_lookup` |
| Independent full-source coefficient formula | [SignedCoefficient.lean](formalization/SignedCoefficient.lean): `signedHistoryCoefficient_source` |
| Exact source multiplicities | `jointHistory_sum`, `signedHistoryNumerator_eq` |
| Universal normalized count identity | `signedHistoryCoefficient_eq` |

Validation: four modules rebuild cleanly in the pinned Lean 4.28.0 image at
default limits. The environment inventory includes all 67 constants from the
two mathematical modules: 36 public declarations, one authored private lemma
and 30 generated constants. With 16 named original-object suppliers, all 83
distinct transitive audits use only `propext`, `Classical.choice`, `Quot.sound`
(119 raw outputs). Thirteen actual imported source/object pairs match the
preserved V115/V124 validation. The independent fresh build produces four
byte-identical objects and the same complete audit log, with no admissions,
custom axioms, native shortcuts or raised limits.
[Independent review](review/REVIEW.md),
[reproducibility evidence](review/REVIEW_VALIDATION.json),
[release validation](VALIDATION.json).

The identity-profile baseline split, numerical a₂/a₄ certification, computational
key correctness, universal correction/count laws, mixed-reader measure/height
remainder and independent signed estimate are not supplied. V158 proves the
coefficient bridge selected by the historical audit; it does not identify this
mixed source with H or close any of the three RH obligations.

The [next target](NEXT_TARGET.md) is the symbolic preserving-profile baseline
split, reusing the already proved original collision normalization. Its value,
sign and quantitative residual control remain separate.
