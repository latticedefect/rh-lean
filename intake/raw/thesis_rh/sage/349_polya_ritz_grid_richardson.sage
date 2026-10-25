"""Polya Ritz minima of D/Var_nu on the saved window families at trapezoid grids 101, 201, 401.

Recomputes the September06PolyaComparisonProbe quantities (radius 2, prime cutoff 64) with the
probe's own functions for the polynomial, Gaussian, compact-bump and combined spans: full and
archimedean generalized Ritz values, retained covariance spectrum, the Phi''/Phi Rayleigh quotient,
and two-step Richardson ratios and extrapolations across the three grids.  2026-09-13.
"""

from sage.all import *
from pathlib import Path
import hashlib
import importlib.util
import json
import numpy as np

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
rh_root = source.parent.parent
probe_source = (
    rh_root / "lean_rh_final" / "RHClose" / "verification" / "September06PolyaComparisonProbe.py"
)
probe_spec = importlib.util.spec_from_file_location("polya_comparison_probe", probe_source)
probe = importlib.util.module_from_spec(probe_spec)
probe_spec.loader.exec_module(probe)

RADIUS = float(2)
PRIME_END = int(64)
GRIDS = [int(101), int(201), int(401)]
TARGET = float(1) / float(8)
THREE = float(3)
COVARIANCE_RELATIVE_CUTOFF = float(10) ** int(-11)
COVARIANCE_ABSOLUTE_CUTOFF = float(10) ** int(-15)


def plain(obj):
    if isinstance(obj, (Integer, int, np.integer)):
        return int(obj)
    return float(obj)


def combined_basis(points):
    return np.column_stack(
        [
            probe.polynomial_basis(points),
            probe.gaussian_basis(points),
            probe.compact_even_bump_basis(points),
        ]
    )


BASES = [
    ("even_polynomials_degrees_2_to_10", probe.polynomial_basis),
    ("five_even_gaussians", probe.gaussian_basis),
    ("five_compact_even_Cinf_bumps", probe.compact_even_bump_basis),
    ("combined_span_of_all_three_saved_families", combined_basis),
]

out_dir = source.parent / "_out"
out_dir.mkdir(exist_ok=True)
rows_path = out_dir / "349_polya_ritz_grid_richardson.jsonl"
rows_path.write_text("")


def append(row):
    with rows_path.open("a") as handle:
        handle.write(json.dumps(row, default=plain) + "\n")
        handle.flush()


ritz = {}
phi_quotient = {}
for count in GRIDS:
    for name, basis_fn in BASES:
        _, _, _, covariance, arch, prime, _ = probe.covariance_and_energy(
            count, RADIUS, PRIME_END, basis_fn
        )
        full, cvals, rank = probe.generalized_eigenvalues(arch + prime, covariance)
        arch_only, _, _ = probe.generalized_eigenvalues(arch, covariance)
        spectrum = sorted(float(x) for x in cvals)
        cutoff = max(spectrum[-1] * COVARIANCE_RELATIVE_CUTOFF, COVARIANCE_ABSOLUTE_CUTOFF)
        retained = [x for x in spectrum if x > cutoff]
        row = {
            "kind": "ritz",
            "grid_points": int(count),
            "basis": name,
            "retained_rank": int(rank),
            "covariance_eigenvalues": spectrum,
            "covariance_condition_retained": retained[-1] / retained[0],
            "full_ritz": sorted(float(x) for x in full),
            "arch_ritz": sorted(float(x) for x in arch_only),
        }
        append(row)
        ritz[(count, name)] = row
        print(
            count,
            name,
            "rank",
            rank,
            "condition",
            repr(row["covariance_condition_retained"]),
            "full_ritz",
            [repr(x) for x in row["full_ritz"][:3]],
            flush=True,
        )
    case = probe.run_case(
        count, RADIUS, PRIME_END, "five_compact_even_Cinf_bumps", probe.compact_even_bump_basis
    )
    phi_row = {"kind": "phi_second_over_phi", "grid_points": int(count)}
    phi_row.update({key: float(value) for key, value in case["phi_second_over_phi"].items()})
    append(phi_row)
    phi_quotient[count] = phi_row
    print(count, "Phi''/Phi", "full_rayleigh", repr(phi_row["full_rayleigh"]), flush=True)


def richardson(coarse, middle, fine):
    coarse, middle, fine = float(coarse), float(middle), float(fine)
    denominator = middle - fine
    extrapolated = fine + (fine - middle) / THREE
    return {
        "values": [coarse, middle, fine],
        "error_ratio": (coarse - middle) / denominator if denominator != float(0) else None,
        "extrapolated": extrapolated,
        "extrapolated_minus_eighth": extrapolated - TARGET,
    }


table = []
for name, _ in BASES:
    ranks = sorted({ritz[(count, name)]["retained_rank"] for count in GRIDS})
    if len(ranks) != 1:
        table.append({"basis": name, "ranks_differ": ranks})
        append({"kind": "richardson", "basis": name, "ranks_differ": ranks})
        continue
    for index in range(ranks[0]):
        values = [ritz[(count, name)]["full_ritz"][index] for count in GRIDS]
        entry = {"basis": name, "ritz_index": int(index)}
        entry.update(richardson(*values))
        table.append(entry)
        append(dict(kind="richardson", **entry))
phi_entry = {"basis": "Phi''/Phi", "ritz_index": None}
phi_entry.update(richardson(*[phi_quotient[count]["full_rayleigh"] for count in GRIDS]))
table.append(phi_entry)
append(dict(kind="richardson", **phi_entry))

print("basis | index | grid101 | grid201 | grid401 | error_ratio | extrapolated | extrapolated-1/8")
for entry in table:
    if "values" not in entry:
        print(entry["basis"], "ranks differ", entry["ranks_differ"])
        continue
    print(
        entry["basis"],
        entry["ritz_index"],
        *[repr(x) for x in entry["values"]],
        repr(entry["error_ratio"]),
        repr(entry["extrapolated"]),
        repr(entry["extrapolated_minus_eighth"]),
    )

receipt = {
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "probe_source": str(probe_source.relative_to(rh_root)),
    "probe_source_sha256": hashlib.sha256(probe_source.read_bytes()).hexdigest(),
    "radius": RADIUS,
    "prime_end": PRIME_END,
    "grids": GRIDS,
    "richardson_formula": "extrapolated = x401 + (x401 - x201)/3; error_ratio = (x101 - x201)/(x201 - x401)",
    "arithmetic": "IEEE double via numpy; trapezoid quadrature; no interval bounds",
    "ritz": [ritz[(count, name)] for count in GRIDS for name, _ in BASES],
    "phi_second_over_phi": [phi_quotient[count] for count in GRIDS],
    "richardson_table": table,
}
(out_dir / "349_polya_ritz_grid_richardson.json").write_text(
    json.dumps(receipt, indent=2, default=plain) + "\n"
)
print("receipt", out_dir / "349_polya_ritz_grid_richardson.json", flush=True)
