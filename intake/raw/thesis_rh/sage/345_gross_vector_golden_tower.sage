"""
345_gross_vector_golden_tower.sage -- 2026-09-13

Diagnose the unsigned Gross-lattice theta map on every measured strict-golden
level.  Sage's QuaternionOrder.ternary_quadratic_form is the trace-zero form
on Z + 2 O; its theta coefficients count the representations used for Gross
points, optimal embeddings, and the Kohnen weight-3/2 lift.

For each strict level P:
  * use the varying LEFT orders of the Brandt right-ideal classes;
  * form the coefficient vector r_D across their ternary theta series;
  * project r_D exactly, in the reciprocal Eichler metric, to the measured
    trace-one golden factor of T_2;
  * find the first admissible discriminants -D with nonzero projection;
  * verify the exact endpoint-sign selection rule.

The unsigned left-order theta map is expected to see only one endpoint sign.
The signed Kohnen/Gross--Kohnen--Zagier lift at level 167 is already supplied
by Chapter 11 receipt 110; it is a different construction.  This receipt does
not identify a Neron--Tate metric or prove a cofinal Polya limit.
"""

from sage.all import *
from pathlib import Path
import json


SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUT = SOURCE.parent / "_out"
OUT.mkdir(exist_ok=True)
STEM = "345_gross_vector_golden_tower"
LOG = (OUT / (STEM + ".log")).open("w")
JSONL = (OUT / (STEM + ".jsonl")).open("w")


def plain(value):
    if isinstance(value, dict):
        return {str(k): plain(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(v) for v in value]
    if isinstance(value, bool) or value is None:
        return value
    if isinstance(value, (int, Integer)):
        return int(value)
    return str(value)


def say(message=""):
    print(message)
    LOG.write(str(message) + "\n")
    LOG.flush()


def rowj(tag, **fields):
    record = {"tag": tag}
    record.update({key: plain(value) for key, value in fields.items()})
    JSONL.write(json.dumps(record, sort_keys=True) + "\n")
    JSONL.flush()


LEVELS = [23, 67, 107, 167, 313, 383]
# The strict factor is x^2 - trace(T_2) x - 1 at these levels (receipt 344).
GOLDEN_TRACE = {23: -1, 67: -1, 107: -1, 167: -1, 313: 1, 383: -1}

say("=" * 92)
say("345: GROSS TRACE-ZERO VECTORS ON THE STRICT GOLDEN TOWER")
say("=" * 92)
say("theta precision at level P: through D = 2P")
say("")

all_pass = True
level_rows = []

for level in LEVELS:
    precision = 2 * level + 1
    module = BrandtModule(level)
    ideals = module.right_ideals()
    dimension = len(ideals)
    hecke_two = module.hecke_matrix(2).change_ring(QQ)
    endpoint = module.hecke_matrix(level).change_ring(QQ)
    identity = identity_matrix(QQ, dimension)
    golden_trace = GOLDEN_TRACE[level]
    golden_operator = (
        hecke_two * hecke_two - golden_trace * hecke_two - identity
    )
    golden_kernel = golden_operator.right_kernel()
    basis_rows = golden_kernel.basis_matrix()

    weights = [QQ(weight) for weight in module.monodromy_weights()]
    weight_diagonal = diagonal_matrix(QQ, weights)
    metric = diagonal_matrix(QQ, [1 / weight for weight in weights])

    left_orders = [ideal.left_order() for ideal in ideals]
    right_orders = [ideal.right_order() for ideal in ideals]
    left_distinct = len(set(str(order.basis_matrix()) for order in left_orders))
    right_distinct = len(set(str(order.basis_matrix()) for order in right_orders))

    theta_series = [
        order.ternary_quadratic_form().theta_series(precision)
        for order in left_orders
    ]

    gram = basis_rows * metric * basis_rows.transpose()
    projector = basis_rows.transpose() * gram.inverse() * basis_rows * metric
    projector_checks = {
        "rank_two": golden_kernel.dimension() == 2,
        "eichler_relation": hecke_two * weight_diagonal
            == weight_diagonal * hecke_two.transpose(),
        "projector_idempotent": projector * projector == projector,
        "projector_image_golden": golden_operator * projector == 0,
        "projector_metric_self_adjoint":
            projector.transpose() * metric == metric * projector,
        "right_order_fixed": right_distinct == 1,
        "left_orders_vary": left_distinct == dimension,
    }

    restricted = gram.inverse() * basis_rows * metric * endpoint * basis_rows.transpose()
    if restricted == identity_matrix(QQ, 2):
        endpoint_sign = 1
    elif restricted == -identity_matrix(QQ, 2):
        endpoint_sign = -1
    else:
        endpoint_sign = 0
    projector_checks["endpoint_scalar_on_golden"] = endpoint_sign in (-1, 1)

    nonzero = []
    for discriminant_abs in range(3, 2 * level + 1):
        # -D is a quadratic-order discriminant only for D = 0 or 3 mod 4.
        if discriminant_abs % 4 not in (0, 3):
            continue
        raw = vector(QQ, [series[discriminant_abs] for series in theta_series])
        projected = projector * raw
        if projected == 0:
            continue
        hecke_ok = golden_operator * projected == 0
        endpoint_ok = endpoint * projected == endpoint_sign * projected
        norm = projected * (metric * projected)
        nonzero.append({
            "D": discriminant_abs,
            "raw_nonzero_cells": sum(entry != 0 for entry in raw),
            "projected_nonzero_cells": sum(entry != 0 for entry in projected),
            "projected_norm": norm,
            "hecke_ok": bool(hecke_ok),
            "endpoint_ok": bool(endpoint_ok),
            "raw": list(raw),
            "projected": list(projected),
        })

    first = nonzero[:8]
    expected_nonzero = endpoint_sign == 1
    selection_rule = bool(nonzero) == expected_nonzero
    local_pass = all(projector_checks.values()) and selection_rule and all(
        row["hecke_ok"] and row["endpoint_ok"] and row["projected_norm"] > 0
        for row in nonzero
    )
    all_pass = all_pass and local_pass

    say(
        "level %3d  H=%2d  tr(a2)=%+d  left/right distinct=%2d/%d  eps=%+d  "
        "nonzero unsigned coefficients=%3d  first D=%s  selection=%s"
        % (
            level,
            dimension,
            golden_trace,
            left_distinct,
            right_distinct,
            endpoint_sign,
            len(nonzero),
            [row["D"] for row in first],
            selection_rule,
        )
    )
    for row in first[:3]:
        say(
            "  D=-%-3d raw support=%2d projected support=%2d norm=%s"
            % (
                row["D"],
                row["raw_nonzero_cells"],
                row["projected_nonzero_cells"],
                row["projected_norm"],
            )
        )

    record = {
        "level": level,
        "dimension": dimension,
        "left_orders_distinct": left_distinct,
        "right_orders_distinct": right_distinct,
        "monodromy_weights": weights,
        "golden_trace": golden_trace,
        "brandt_endpoint_sign": endpoint_sign,
        "checks": projector_checks,
        "number_nonzero_discriminants": len(nonzero),
        "expected_nonzero": expected_nonzero,
        "selection_rule": selection_rule,
        "first_nonzero": first,
        "all_nonzero_discriminants": [row["D"] for row in nonzero],
        "pass": local_pass,
    }
    level_rows.append(record)
    rowj("level", **record)

say("")
say("BOUNDARY")
say("  varying left orders, not the fixed right order: checked")
say("  exact reciprocal-Eichler projection to each measured trace-one golden factor: checked")
say("  unsigned theta vectors hit exactly eps=+1 and vanish at eps=-1: %s" % all_pass)
say("  the missing eps=-1 packet needs the signed Kohnen/GKZ construction (receipt 110 at 167)")
say("  Neron--Tate normalization and cofinal Polya limit: not supplied")

rowj(
    "boundary",
    levels=LEVELS,
    all_selection_checks_pass=all_pass,
    unsigned_theta_detects_only_positive_endpoint=True,
    constructs_all_sign_gross_lattice_vectors=False,
    identifies_neron_tate_height=False,
    proves_cofinal_polya_limit=False,
    proves_RH=False,
)

JSONL.close()
LOG.close()

if not all_pass:
    raise RuntimeError("one or more Gross-vector checks failed")
