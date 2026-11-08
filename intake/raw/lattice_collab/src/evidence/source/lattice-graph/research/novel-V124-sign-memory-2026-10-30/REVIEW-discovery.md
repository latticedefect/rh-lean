# V124 independent discovery review

2026-10-30. Reviewer: `/root/v124_independent_review`, a fresh nonauthor.
**PASS at the `exact_external` scope below.** No Lean theorem about complete
coprime-to-6 calibration support is supplied by this review. No source or data
was edited, and the 29,030,400-path enumeration was not repeated.

The reviewed chain is `prepare.py` → `filter-input.txt`/`prepared.npz` and the
eight literal `octB` rows in `basis12.txt` → `coprime_paths.cpp` (including
`parity_screen.cpp` and `filter.cpp`) → `coprime6-paths.csv` →
`certify_coprime.py` → `coprime6-certificate.json`. The saved run logs report
29,030,400 paths and 576 survivors. The earlier representative-fingerprint
screens are not used as exhaustive classification evidence: zero-net buckets
can hide unequal profiles, and one representative need not certify a bucket.

The per-path program explicitly visits every `(i2,i3,order)` in the cached
2160-by-6720 Cartesian product, for both orders. It retains each passing path
with its sign/order and indices. Its test is rejection by a necessary
arithmetic condition, never acceptance by sampled profile equality. The
certificate then groups survivors by their entire exact 8-by-8 raw matrix;
that equality is stronger than equality of field-norm profiles. It records
both signs rather than discarding an initially balanced fingerprint bucket.
The reviewed `discovery/counts/REPRODUCE.md` records the exact C++17 compile
command and 16-thread invocation, followed by the Python certificate command.
Its warning that parallel CSV order can vary is correct: reproducibility
compares sorted path triples and exact matrix multiplicities.

For stored shell vectors `x12,z12` and a stored lattice basis vector `b12`,
write `v=L_z12 L_x12 b12` (or the reverse order). The physical normalized
profile value on `b12/12` is exactly

```
9 Q = 9 fieldNormPoly(v) / (12^24 * 6^4).
```

The denominator before cancellation is `2^52 * 3^28`. Therefore integrality
is equivalent to divisibility of the integer polynomial by `2^52 * 3^26`.
`fieldLow` uses defined unsigned 64-bit arithmetic, so its low 52 bits are
the exact residue modulo `2^52`, including negative input coordinates.
`threeIntegral` reduces each polynomial stage modulo `3^26=2541865828329`
using signed 128-bit intermediates. These are exact modular tests, not
floating calculations or probabilistic tests.

I independently read the original `Octavians24.lean` multiplication table,
confirmed the prepared tensor and filter input match it and the immutable
cache, and confirmed all eight test vectors are precisely its `octB` rows.
Conservative bounds from the actual input maxima are `|x12|≤12`, `|z12|≤18`,
`|b12|≤32`, `|T|≤6`. Even the deliberately loose bound
`|L_z12 L_x12 b12|≤1,019,215,872` is safe for all signed 64-bit matrix steps.
The initial quadratic forms and subsequent reduced modular squares are safe
in signed 128-bit arithmetic. The numpy matrix products in the certificate
are likewise below signed 64-bit limits; `fn` converts to Python integers
before degree-eight arithmetic.

An independent read-only Python calculation, using arbitrary-precision
integer matrix multiplication and `Fraction`, verified:

- Exactly 576 distinct CSV paths, with the same order and indices as every
  certificate record; 288 positive and 288 negative.
- All 4,608 recorded basis values, recomputed from the original table;
  each has denominator one after the exact factor above.
- Exactly 144 distinct raw matrices, each with two positive and two negative
  paths; every matrix and record in `matrix_pairing` matches the recomputation.
- The original source/cache hashes, prepared arrays, filter-input prefix,
  and literal basis provenance all agree. The largest actual coordinate
  encountered among the recomputed survivor outputs was 20,736.

Thus the surviving cached signed **transformation measure** is zero.
Every common normalization, test function and exterior continuation respects
that cancellation. It does not imply that every survivor matches an actual
target profile, that the entire source is zero, or that internal insertion
can be reconstructed from the endpoint matrix. The common source probability
coefficient is `1/(2160*6720)`; square-root shell normalization is different
but also common to both orders and therefore preserves this zero measure.

For an actual ordered `(n,n)` target, physical lattice closure and nine-times
field-norm integrality give an integer numerator over `n^8` at any physical
lattice input. If `gcd(n,6)=1`, a matching mixed profile can have no remaining
2- or 3-denominator at these inputs. Equality on the actual sphere extends
to these inputs by common degree-eight homogeneity. This explains why a
failed test excludes equality; passing all eight tests is only necessary.
The universal intended-object version still needs a Lean proof of this
general input argument and a complete finite classification tied to the
canonical shells, or a structural proof replacing the enumeration.
`prepare.py` checks membership, norms, uniqueness, and the external theta
counts 2160 and 6720; it is not a Lean completeness proof.

I also inspected `HISTORY.md`, its original-table checker, the two-profile
certificate code and the surviving-class certificate code. Their boundaries
are appropriate: full polynomial equality is used for the selected profile
classes; a histogram at one input is not a global inserted-function identity.
The sixteen sign variants, the target counts 8+8, and the 20+4 surviving
class remain external evidence. The separate Lean review covers only four
representative histories. Endpoint-map equality permits both common exterior
contexts; equality of `Q ∘ W` alone permits common right composition and
need not permit common left composition. Interior insertion requires the
retained factors. Root levels 16 and 24 branch from 8, with joint level 48;
the synthetic signed prime-power example is not the original gate's weights.

No correction to the screened arithmetic or 576-path certificate is required.
The next proof-facing obligation is the universal canonical-shell support
classification just stated. Neither that classification nor the complete-shell
fixed-i symmetry would supply the original-weight signed estimate. Uniform
transfer, signed every-height control, and the exact moving-height RH
implication remain separate open obligations.

Reviewed SHA-256 values:

| Artifact in `discovery/counts` | SHA-256 |
| --- | --- |
| `coprime6-certificate.json` | `5139fc8e0bdd315eb678a2de3889e2c19d3e8e4af3c488f7938cd40fc8f4252b` |
| `coprime6-paths.csv` | `e6f7872f13f40979a2ae04e6467aa23da2602d841a0fd32e100c576057079c89` |
| `coprime_paths.cpp` | `a11fb0911b6367210924df8d0110ed58fd73241807c6f2df617cc64ce9743d1d` |
| `parity_screen.cpp` | `4b6de3ecfc9eb624871c06463a02466aab1b21b1681ee84f18e7183b00159573` |
| `certify_coprime.py` | `44245d023a1a2ced3e44412109561a5f10170d061f7436876b0278b310ca8cbd` |
| `prepared.npz` | `a3af77e180079b8429124be4ba1ab0a622ec0bcdff13aeb541db1482364b02bb` |
| `filter-input.txt` | `2be051854e58c97dd5570ccfe6ad0bbc6194f234fdb02c9d92f8c8936a69e151` |
| `basis12.txt` | `40148412a76d90c4056178b960a62ea74b6a70728260a203e2016b8371a2a881` |

The original source hash is
`65db7bd884837aad5b502ec7e060af4d9cf5611cdc8e2d19edbe66cb329e8458`;
the immutable shell cache hash is
`b3495726fa80e03cb54d3177fb2551a59295b648c385af8f0e41e7e0f17c9ab1`.
These match `preparation.json`. No reviewer jobs remain live.
