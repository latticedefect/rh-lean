"""
344_golden_tower_born_frame.sage -- 2026-09-12

AN EXACT CROSS-LEVEL TEST OF THE GOLDEN BORN-SQUARE MECHANISM
==========================================================================

For a normalized golden Hecke eigenpacket f at level P, a linear all-tooth
amplitude collapses on the eigenline:

    sum_n c_n T_n psi_f = (sum_n c_n a_n(f)) psi_f.

Its Born photon load is therefore the rank-one quadratic form

    ||psi_f||^2 |sum_n c_n a_n(f)|^2.

Keeping both real embeddings gives the rational, positive-semidefinite Gram

    G_f(m,n) = Tr_{Q(sqrt(5))/Q}(a_m(f) a_n(f)).

The novel global question is whether stacking the actual golden packets across
the golden levels repairs the one-packet rank collapse.  Fricke is retained,
not erased: every packet is sorted into its W_P=+1 or W_P=-1 sector using the
endpoint identity a_P(f)=epsilon_f.  Because W_P commutes with every T_n, the
complete cross-prime amplitude stays in that sector, while its Born square is
W_P-even.  This receipt forms

    G_S(m,n) = sum_{f in S} Tr(a_m(f) a_n(f))

on the COMPLETE prime-power tooth set m,n <= X, not only on the primes.  It
tests two families separately:

  strict eighth: minpoly(a_2) is x^2 +/- x - 1, so Tr(a_2)^2/(4*2)=1/8;
  full sqrt5:    also includes x^2 +/- 3*x + 1, whose trace square gives 9/8.

The scale-free finite one-eighth test is

    G_S >= (1/8) diag(G_S).

Equivalently, the least generalized eigenvalue of (G_S,diag(G_S)) is at
least 1/8.  This does not fit a scale, choose an adapter, use Deligne, or use
a Pólya/Weil matrix.  It asks only whether the actual cross-level Born
interference pays one eighth of its own toothwise diagonal.

Registered falsifiers:

  F1  The strict-eighth family does not gain full rank on a tested complete
      prime-power support.
  F2  Its exact shifted Gram G-(1/8)diag(G) has a negative direction.
  F3  Positivity appears only after adding trace-three packets, which changes
      the golden coefficient from 1/8 to 9/8.

Even a pass is only a finite tower-frame result.  RH would still require a
cofinal arithmetic family, a uniform lower-frame theorem on growing supports,
and the proved window/Polya identification.  A failure identifies the missing
ingredient without replacing it by an arbitrary square-root adapter.

Engine: SageMath >= 10 with PARI/GP
Tier: exact rational Gram matrices and certified algebraic-real sign counts
"""

from sage.all import *
from pathlib import Path
import json
import numpy as np
import os


SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUT = SOURCE.parent / "_out"
OUT.mkdir(exist_ok=True)
STEM = "344_golden_tower_born_frame"
LOG = (OUT / (STEM + ".log")).open("w")
JSONL = (OUT / (STEM + ".jsonl")).open("w")


def say(message=""):
    print(message)
    LOG.write(str(message) + "\n")
    LOG.flush()


def plain(value):
    if isinstance(value, dict):
        return {str(key): plain(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(item) for item in value]
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, (int, Integer)):
        return int(value)
    if value in QQ:
        return str(QQ(value))
    return str(value)


def rowj(tag, **fields):
    record = {"tag": tag}
    record.update({key: plain(value) for key, value in fields.items()})
    JSONL.write(json.dumps(record, sort_keys=True) + "\n")
    JSONL.flush()


def prime_power_support(cutoff):
    support = set()
    for prime in prime_range(2, cutoff + 1):
        power = ZZ(prime)
        while power <= cutoff:
            support.add(int(power))
            power *= prime
    return sorted(support)


def certified_inertia(symmetric_matrix):
    """Exact sign count through isolated real-algebraic roots of charpoly."""
    roots = symmetric_matrix.charpoly().roots(AA)
    positive = sum(mult for root, mult in roots if root > 0)
    zero = sum(mult for root, mult in roots if root == 0)
    negative = sum(mult for root, mult in roots if root < 0)
    assert positive + zero + negative == symmetric_matrix.nrows()
    return int(positive), int(zero), int(negative)


def generalized_roots(gram):
    diagonal = diagonal_matrix(QQ, gram.diagonal())
    assert all(value > 0 for value in diagonal.diagonal())
    # D^(-1)G is similar to the symmetric D^(-1/2)GD^(-1/2), so all
    # algebraic-real roots below are the generalized eigenvalues of (G,D).
    roots = (diagonal.inverse() * gram).charpoly().roots(AA)
    expanded = []
    for root, multiplicity in roots:
        expanded.extend([root] * multiplicity)
    expanded.sort()
    return expanded


RUNGS = [23, 67, 73, 103, 107, 167, 193, 313, 383]
STRICT = {"x^2 + x - 1", "x^2 - x - 1"}
TRACE_THREE = {"x^2 + 3*x + 1", "x^2 - 3*x + 1"}
FULL = STRICT | TRACE_THREE
CUTOFFS = [13, 23, 47]
MAX_CUTOFF = max(CUTOFFS)
FULL_SUPPORT = prime_power_support(MAX_CUTOFF)
PRIME_SUPPORT = list(prime_range(2, MAX_CUTOFF + 1))
COMPUTE_PETERSSON = os.environ.get("GOLDEN_TOWER_PETERSSON") == "1"

gp.eval("default(realprecision, 80); default(parisize, 800000000);")
Ry = PolynomialRing(QQ, "y")

orbit_records = []

say("=" * 92)
say("344: EXACT GOLDEN-TOWER BORN FRAME")
say("=" * 92)
say("complete prime-power support through %d: %s" % (MAX_CUTOFF, FULL_SUPPORT))
say("")

for level in RUNGS:
    gp.eval("mf = mfinit([%d,2],0); E = mfeigenbasis(mf);" % level)
    number_of_orbits = int(gp.eval("#E"))
    for orbit in range(1, number_of_orbits + 1):
        minpoly_a2 = gp.eval("minpoly(mfcoefs(E[%d],2)[3],x)" % orbit).strip()
        if minpoly_a2 not in FULL:
            continue
        gp.eval("F = E[%d]; fpol = mfparams(F)[4]; co = mfcoefs(F,%d);" % (
            orbit,
            max(MAX_CUTOFF, level),
        ))
        field_polynomial_text = gp.eval("fpol").strip()
        field_polynomial = Ry(field_polynomial_text.replace("^", "**"))
        field = NumberField(field_polynomial, "yy")
        yy = field.gen()

        def coefficient(integer):
            lifted = gp.eval("lift(co[%d])" % (integer + 1)).strip()
            return field(Ry(lifted.replace("^", "**"))(yy))

        values = {integer: coefficient(integer) for integer in FULL_SUPPORT}
        endpoint = coefficient(level)
        assert endpoint in (field(1), field(-1))
        fricke_sign = int(endpoint)
        # The Born photon residue is not equally weighted across embeddings.
        # For a_1-normalized forms, receipt 338 identifies its canonical weight
        # with the Petersson Gram.  PARI divides by [SL2(Z):Gamma_0(P)]=P+1;
        # retain both that Rankin-residue normalization and the unnormalized
        # modular-form norm rather than fitting either one.
        embedding_vectors = []
        petersson_normalized = []
        if COMPUTE_PETERSSON:
            gp.eval("rts = polroots(fpol); fs = mfsymbol(mf,F); PM = mfpetersson(fs);")
            for embedding in [1, 2]:
                vector_values = []
                for integer in FULL_SUPPORT:
                    gp_value = gp.eval(
                        "real(subst(lift(co[%d]),y,rts[%d]))"
                        % (integer + 1, embedding)
                    ).strip()
                    vector_values.append(float(gp_value))
                embedding_vectors.append(vector_values)
                petersson_normalized.append(
                    float(gp.eval("real(PM[%d,%d])" % (embedding, embedding)).strip())
                )
            assert all(weight > 0 for weight in petersson_normalized)
        gram = matrix(
            QQ,
            len(FULL_SUPPORT),
            len(FULL_SUPPORT),
            lambda i, j: (values[FULL_SUPPORT[i]] * values[FULL_SUPPORT[j]]).trace(),
        )
        trace_a2 = values[2].trace()
        trace_square_phase = trace_a2 ** 2 / QQ(8)
        expected = QQ(1) / 8 if minpoly_a2 in STRICT else QQ(9) / 8
        assert trace_square_phase == expected
        record = {
            "level": level,
            "orbit": orbit,
            "minpoly_a2": minpoly_a2,
            "strict_eighth": minpoly_a2 in STRICT,
            "trace_a2": trace_a2,
            "phase": trace_square_phase,
            "fricke_sign": fricke_sign,
            "embedding_vectors": embedding_vectors,
            "petersson_normalized": petersson_normalized,
            "values": values,
            "gram": gram,
        }
        orbit_records.append(record)
        say(
            "level %3d orbit %2d  %-19s  eps=%+d  Tr(a2)=%2d  phase=%s  one-packet-rank=%d"
            % (
                level,
                orbit,
                minpoly_a2,
                fricke_sign,
                trace_a2,
                trace_square_phase,
                gram.rank(),
            )
        )
        rowj(
            "orbit",
            level=level,
            orbit=orbit,
            minpoly_a2=minpoly_a2,
            strict_eighth=minpoly_a2 in STRICT,
            fricke_sign=fricke_sign,
            trace_a2=trace_a2,
            phase=trace_square_phase,
            one_packet_rank=gram.rank(),
            petersson_normalized=petersson_normalized,
        )


def analyze(family_name, selected_records, cutoff, top_level=None):
    support = prime_power_support(cutoff)
    indices = [FULL_SUPPORT.index(integer) for integer in support]
    records = [
        record
        for record in selected_records
        if top_level is None or record["level"] <= top_level
    ]
    gram = zero_matrix(QQ, len(support))
    for record in records:
        gram += record["gram"].matrix_from_rows_and_columns(indices, indices)
    rank = gram.rank()
    diagonal = diagonal_matrix(QQ, gram.diagonal())
    shifted = gram - (QQ(1) / 8) * diagonal
    inertia = certified_inertia(shifted)
    roots = generalized_roots(gram)
    below_eighth = sum(root < QQ(1) / 8 for root in roots)
    at_eighth = sum(root == QQ(1) / 8 for root in roots)
    minimum = roots[0]
    passes = below_eighth == 0
    say(
        "%-14s top=%-3s X=%-2d packets=%2d embeddings=%2d teeth=%2d rank=%2d "
        "lambda_min=%-16s shifted inertia=%s pass_1/8=%s"
        % (
            family_name,
            "all" if top_level is None else top_level,
            cutoff,
            len(records),
            2 * len(records),
            len(support),
            rank,
            str(minimum.n(digits=12)),
            inertia,
            passes,
        )
    )
    rowj(
        "tower_test",
        family=family_name,
        top_level=top_level,
        cutoff=cutoff,
        support=support,
        packets=len(records),
        real_embeddings=2 * len(records),
        rank=rank,
        generalized_eigenvalues=[str(root.n(digits=18)) for root in roots],
        below_eighth=below_eighth,
        at_eighth=at_eighth,
        shifted_inertia=inertia,
        passes_one_eighth=passes,
    )
    return {
        "rank": rank,
        "teeth": len(support),
        "minimum": minimum,
        "inertia": inertia,
        "passes": passes,
    }


def analyze_petersson(family_name, selected_records, cutoff, normalization):
    """Numerical spectral test with the two canonical receipt-338 weights."""
    support = prime_power_support(cutoff)
    indices = [FULL_SUPPORT.index(integer) for integer in support]
    gram = np.zeros((len(support), len(support)), dtype=float)
    for record in selected_records:
        for embedding in range(2):
            row = np.asarray(record["embedding_vectors"][embedding], dtype=float)[indices]
            weight = record["petersson_normalized"][embedding]
            if normalization == "unnormalized_cell_norm":
                weight *= record["level"] + 1
            elif normalization != "rankin_residue":
                raise ValueError(normalization)
            gram += weight * np.outer(row, row)
    diagonal = np.diag(gram)
    assert np.min(diagonal) > 0
    inverse_sqrt = np.diag(1.0 / np.sqrt(diagonal))
    correlation = inverse_sqrt @ gram @ inverse_sqrt
    correlation = (correlation + correlation.T) / 2.0
    eigenvalues = np.linalg.eigvalsh(correlation)
    shifted_eigenvalues = np.linalg.eigvalsh(correlation - np.eye(len(support)) / 8.0)
    rank = int(np.sum(eigenvalues > 1.0e-9))
    passes = bool(np.min(shifted_eigenvalues) >= -1.0e-9)
    say(
        "%-14s %-22s X=%-2d teeth=%2d rank=%2d lambda_min=% .12g "
        "shift_min=% .12g pass_1/8=%s"
        % (
            family_name,
            normalization,
            cutoff,
            len(support),
            rank,
            np.min(eigenvalues),
            np.min(shifted_eigenvalues),
            passes,
        )
    )
    rowj(
        "petersson_tower_test",
        family=family_name,
        normalization=normalization,
        cutoff=cutoff,
        support=support,
        packets=len(selected_records),
        rank=rank,
        generalized_eigenvalues=[float(value) for value in eigenvalues],
        shifted_minimum=float(np.min(shifted_eigenvalues)),
        passes_one_eighth=passes,
        numerical_not_exact=True,
    )
    return passes


strict_records = [record for record in orbit_records if record["strict_eighth"]]
full_records = list(orbit_records)

say("")
say("INVOLUTION-CANDIDATE NEGATIVE UNIT PAIRS IN EACH PRIME WAVE")
all_pair_rows = []
for record in orbit_records:
    negative_rational_pairs = []
    negative_unit_pairs = []
    product_reappears_at_prime = []
    for pair_index, prime_left in enumerate(PRIME_SUPPORT):
        for prime_right in PRIME_SUPPORT[pair_index + 1:]:
            product = record["values"][prime_left] * record["values"][prime_right]
            if product in QQ and QQ(product) < 0:
                item = [prime_left, prime_right, str(QQ(product))]
                negative_rational_pairs.append(item)
                if product == -1:
                    negative_unit_pairs.append(item)
                for target_prime in PRIME_SUPPORT:
                    if record["values"][target_prime] == product:
                        product_reappears_at_prime.append(
                            [prime_left, prime_right, target_prime, str(QQ(product))]
                        )
    pair_row = {
        "level": record["level"],
        "orbit": record["orbit"],
        "strict_eighth": record["strict_eighth"],
        "fricke_sign": record["fricke_sign"],
        "negative_rational_pairs": negative_rational_pairs,
        "negative_unit_pairs": negative_unit_pairs,
        "product_reappears_at_prime": product_reappears_at_prime,
    }
    all_pair_rows.append(pair_row)
    say(
        "level %3d orbit %2d eps=%+d strict=%-5s  negative rational=%2d  "
        "unit -1=%2d  product repeats at prime=%2d"
        % (
            record["level"],
            record["orbit"],
            record["fricke_sign"],
            record["strict_eighth"],
            len(negative_rational_pairs),
            len(negative_unit_pairs),
            len(product_reappears_at_prime),
        )
    )
    if negative_unit_pairs:
        say("    unit pairs: %s" % negative_unit_pairs)
    if product_reappears_at_prime:
        say("    repeated products (q,r,s,value): %s" % product_reappears_at_prime)
    rowj("negative_pair_scan", **pair_row)

say("")
say("CUMULATIVE STRICT-EIGHTH FRAME ON THE RECEIPT-343 SUPPORT n <= 13")
strict_cumulative = []
for top_level in RUNGS:
    if not any(record["level"] <= top_level for record in strict_records):
        continue
    strict_cumulative.append(analyze("strict", strict_records, 13, top_level))

say("")
say("FINAL NINE-RUNG TOWER: STRICT 1/8 FAMILY VS FULL sqrt(5) FAMILY")
final_results = {}
for cutoff in CUTOFFS:
    final_results[("strict", cutoff)] = analyze("strict", strict_records, cutoff)
    final_results[("full_sqrt5", cutoff)] = analyze("full_sqrt5", full_records, cutoff)

say("")
if COMPUTE_PETERSSON:
    say("CANONICAL BORN WEIGHTS FROM THE PETERSSON/RANKIN PHOTON RESIDUE")
    for cutoff in CUTOFFS:
        for normalization in ["rankin_residue", "unnormalized_cell_norm"]:
            analyze_petersson("strict", strict_records, cutoff, normalization)
            analyze_petersson("full_sqrt5", full_records, cutoff, normalization)
else:
    say("Petersson weights skipped (set GOLDEN_TOWER_PETERSSON=1 for the slow optional pass).")

say("")
say("FRICKE-ORGANIZED STRICT FRAME: EACH COMPLETE WAVE SQUARES INTO W-EVEN")
for fricke_sign in [1, -1]:
    sector_records = [
        record for record in strict_records if record["fricke_sign"] == fricke_sign
    ]
    analyze("strict_eps_%+d" % fricke_sign, sector_records, 13)

# The off-diagonal entries are the cross-prime interference terms.  They must
# be present: deleting them would replace the complete squared wave by an
# incoherent tooth sum and would make the one-eighth comparison tautological.
strict_support_13 = prime_power_support(13)
strict_indices_13 = [FULL_SUPPORT.index(integer) for integer in strict_support_13]
strict_gram_13 = sum(
    (
        record["gram"].matrix_from_rows_and_columns(
            strict_indices_13, strict_indices_13
        )
        for record in strict_records
    ),
    zero_matrix(QQ, len(strict_support_13)),
)
strict_off_diagonal_13 = strict_gram_13 - diagonal_matrix(QQ, strict_gram_13.diagonal())
assert strict_off_diagonal_13 != 0
rowj(
    "cross_prime_interference",
    family="strict",
    cutoff=13,
    support=strict_support_13,
    nonzero_off_diagonal_entries=sum(value != 0 for value in strict_off_diagonal_13.list()),
    off_diagonal_frobenius_square=sum(value * value for value in strict_off_diagonal_13.list()),
    fricke_commuting_wave_squares_even=True,
)

assert len(strict_records) == 6
assert len(full_records) == 10
assert all(record["gram"].rank() <= 2 for record in orbit_records)

say("")
say("BOUNDARY")
say("  strict trace-one packets : %d (12 real embeddings)" % len(strict_records))
say("  all sqrt(5) packets      : %d (20 real embeddings)" % len(full_records))
say("  a single packet has rank at most two after retaining both embeddings: PASS")
say("  Fricke sectors are retained through eps=a_P; every sector wave has an even Born square.")
say("  off-diagonal Gram entries retain, rather than average away, cross-prime interference.")
if COMPUTE_PETERSSON:
    say("  Petersson tests use receipt-338 weights fixed before this run; they are numerical diagnostics.")
say("  finite tower tests above are exact arithmetic tests, not an RH proof.")
say("  a positive finite test would still require a cofinal uniform frame theorem and the window map.")
say("  a failed test is a falsifier for this linear Born-frame ansatz on the displayed support.")

rowj(
    "boundary",
    strict_packets=len(strict_records),
    full_sqrt5_packets=len(full_records),
    single_packet_rank_at_most_two=True,
    fricke_endpoint_signs_retained=True,
    complete_wave_square_is_fricke_even=True,
    cross_prime_interference_retained=True,
    petersson_weights_tested=COMPUTE_PETERSSON,
    every_strict_packet_has_negative_unit_pair=all(
        row["negative_unit_pairs"] for row in all_pair_rows if row["strict_eighth"]
    ),
    arbitrary_adapter_used=False,
    deligne_used=False,
    proves_RH=False,
    remaining_if_pass="cofinal uniform lower frame plus exact Polya window identification",
)

JSONL.close()
LOG.close()
