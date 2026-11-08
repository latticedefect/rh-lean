# V128 retained joint state on the saved 576 paths

2026-10-30. **Exact external finite certificate; independent review pending.**
Both branches are retained per history throughout. No choice or averaging is
used. The joint state has a nonzero signed response, but this population does
**not** have two zero marginals: its original marginal is zero and its inserted
marginal is nonzero. No universal theorem or signed RH bound is proved here.

## Exact objects and result

For each of V124's 576 saved original necessary-coprime6-compatible histories,
retain the literal order, sign, original shell indices and physical factors
`x=x12/12`, `z=z12/12`. Order 0 is positive with inner x and outer z; order 1
is negative with inner z and outer x. With `H=L_i`, the retained state is

    (M_h,N_h) = (L_outer L_inner, L_outer H L_inner).

These are raw integer matrices; write `W_h=M_h/(144 sqrt6)` and
`V_h=N_h/(144 sqrt6)` for the physical maps. The original 288 positive and 288 negative histories all
remain in the certificate. Independent antipodes mean `(M,N)~(±M,±N)`;
this quotient is sufficient only for observations even in each endpoint.
The raw matrices and all factor labels remain available for other operations.

| Observable | Classes | Nonzero signed classes | Signed L1 count |
|---|---:|---:|---:|
| Original projective matrix | 72 | 0 | 0 |
| Inserted projective matrix | 78 | 12 | 48 |
| Joint projective matrices | 132 | 120 | 480 |
| Original Q at y* | 9 | 0 | 0 |
| Inserted Q at y* | 15 | 8 | 48 |
| Joint `(Q,Q_inserted)` at y* | 31 | 27 | 224 |
| Ratio `Q_inserted/Q` at y* | 23 | 21 | 144 |

Here `y*=(1+sqrt2+sqrt3)/sqrt6`; L1 count means `sum |positive-negative|`,
without a factor of one half. For the original probability normalization,
divide all counts by `2160*6720=14515200`. The joint matrix classes contain
60 positive-only classes of four paths, 60 negative-only classes of four,
and 12 balanced classes of four paths of each sign. This is substantial
retained signed information, without asserting that projective matrix
inequality implies field-norm profile inequality. The Q computation supplies
an independent pointwise certificate of a nonzero joint observable.

All 576 evaluated pairs have both Q values strictly positive. Both-zero,
original-only-zero and inserted-only-zero counts are explicitly zero in the
JSON; no ratio is formed at a zero.

## Concrete response and compensation scope

The joint value `(73/729,25/81)` occurs with 24 positive and zero negative
paths. One positive record is `(order,i2,i3)=(0,1815,2842)` with

    x12=(0,0,-4,0,-12,0,0,4),
    z12=(-18,0,0,4,0,0,-2,0).

Its original and inserted raw images of `Y=(1,1,1,0,0,0,0,0)` are
`(0,-72,48,120,144,216,-384,-120)` and
`(-288,216,-336,-24,-432,72,-96,-24)`, respectively. The physical outputs
divide these vectors by 864. Across all saved paths the exact cross moment is

    sum_h sign(h) Q(W_h y*) Q(V_h y*) = -30724096/14348907,

or `-30004/203395756725` after the original probability normalization.
This moment is a diagnostic readout of the retained pair, not a replacement
for the actual clock or an identification with G/H.

The insertion compensation reindexes the outer factor by
`J(b)=-(i star b) star i`. All eight columns of
`L_(J b) H L_a = H L_b L_a` were checked for every saved path. This reindexing
stays inside the saved set for all 288 positive paths and 264 negative paths;
**24 negative paths leave it**. Therefore complete-shell compensation does
not make this restricted inserted marginal zero. This does not contradict
the earlier scalar-selector cancellation, which used the inserted preimages
of all original surviving profiles, rather than insertion on these same
retained histories. The 576 paths are not claimed complete for a joint reader.

## Strongest next statement and remaining input

The finite exact result supports a precise eventual Lean target: define this
actual indexed population, prove its factor membership and both literal maps,
then prove the displayed joint cross moment. No shell completeness premise is
needed for that finite statement. For the actual clock, retaining the same
pair also gives the paper identity, for every real t,

    sum_h sign(h) g_t(V_h y*) conjugate(g_t(W_h y*))
      = sum_r c_r exp(-i*t*log(r)/8),

where the JSON gives all 23 positive ratios and integer signed counts `c_r`.
The nonzero ratio histogram is genuine joint phase information; this finite
exponential sum vanishes at t=0 and no every-height gain is asserted.

Before promoting this to signed-control discovery, establish a complete-source
joint-return calibration with a nonzero, exactly identified coefficient of
the unchanged arithmetic reader. Its independent bound must preserve original
Mangoldt weights, every prime power, taper, exact cutoff and actual height.
Neither that calibration nor an independent bound is supplied by this screen.
The general fact that joint state can retain information lost by marginals
was already recorded in V124; only this actual support test is new here.

## Reproduction and freeze

Run `python3 lattice-graph/research/novel-V128-signed-control-2026-10-30/joint/check_joint_state.py`
from the repository root. The standard-library script reads frozen source
tables and the saved 576 records, checks every original matrix against its
saved certificate, proves each factor's physical lattice membership by exact
integer reconstruction, checks both matrix normalizations, and cross-checks
every Q value using literal field multiplication and conjugation. No complete
shell scan or approximate arithmetic occurs. The output is byte-deterministic;
`MANIFEST.json` records source and artifact hashes. Full raw matrices, path
records and separate positive/negative histograms are preserved. No job is live.
