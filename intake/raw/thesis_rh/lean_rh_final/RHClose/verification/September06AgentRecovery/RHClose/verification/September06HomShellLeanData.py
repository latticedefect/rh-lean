#!/usr/bin/env python3
"""Generate exact Lean certificate tables from September06HomShellExport.json.

This generator does not run Lean and does not use B167 to construct any table.
It verifies every integer certificate before writing HomShellData167.lean.
"""

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path


SCRIPT_PATH = Path(__file__).resolve()
VERIFY_DIR = SCRIPT_PATH.parent
RH_CLOSE = VERIFY_DIR.parent
LEAN_ROOT = RH_CLOSE.parent
EXPORT_PATH = VERIFY_DIR / "September06HomShellExport.json"
ROOT_CHECK_PATH = VERIFY_DIR / "September06HomShellRootCheck.json"
ACTIVE_BRANDT_PATH = LEAN_ROOT / "ClassicalRH/BrandtData.lean"
LEAN_PATH = RH_CLOSE / "HomShellData167.lean"
RECEIPT_PATH = SCRIPT_PATH.with_suffix(".json")


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def q(value):
    return Fraction(value["num"], value["den"])


def qmatrix(value):
    return [[q(entry) for entry in row] for row in value]


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def matscale(c, a):
    return [[c * value for value in row] for row in a]


def identity(n, scalar=1):
    return [[scalar if i == j else 0 for j in range(n)] for i in range(n)]


def determinant(a):
    """Exact fraction-free-enough Gaussian determinant for the 4 x 4 data."""
    work = [[Fraction(value) for value in row] for row in a]
    answer = Fraction(1)
    for column in range(len(work)):
        pivot = next((row for row in range(column, len(work))
                      if work[row][column] != 0), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            work[column], work[pivot] = work[pivot], work[column]
            answer = -answer
        pivot_value = work[column][column]
        answer *= pivot_value
        for j in range(column, len(work)):
            work[column][j] /= pivot_value
        for row in range(column + 1, len(work)):
            multiplier = work[row][column]
            for j in range(column, len(work)):
                work[row][j] -= multiplier * work[column][j]
    return answer


def as_int(value):
    assert value.denominator == 1
    return int(value)


def int_matrix(value):
    return [[as_int(entry) for entry in row] for row in value]


def lean_int(value):
    value = int(value)
    return str(value) if value >= 0 else f"({value})"


def lean_vector(values):
    return "![" + ", ".join(lean_int(value) for value in values) + "]"


def lean_matrix(value, indent):
    rows = [lean_vector(row) for row in value]
    if len(rows) == 1:
        return "![" + rows[0] + "]"
    continuation = " " * indent
    return "![" + (",\n" + continuation).join(rows) + "]"


def lean_matrix_table(name, value):
    lines = [
        f"def {name} : ClassIndex → ClassIndex → Matrix Coordinate Coordinate ℤ :=",
        "  ![",
    ]
    for i, row in enumerate(value):
        matrices = []
        for item in row:
            matrices.append(lean_matrix(item, 7))
        row_text = "![" + (",\n      ").join(matrices) + "]"
        suffix = "," if i + 1 < len(value) else ""
        lines.append("    " + row_text.replace("\n", "\n    ") + suffix)
    lines.append("  ]")
    return "\n".join(lines)


def lean_scalar_table(name, value):
    rows = [lean_vector(row) for row in value]
    return (
        f"def {name} : ClassIndex → ClassIndex → ℤ :=\n"
        "  ![" + (",\n    ").join(rows) + "]"
    )


def lean_bound_table(name, value):
    rows = ["![" + ", ".join(lean_vector(bound) for bound in row) + "]"
            for row in value]
    return (
        f"def {name} : ClassIndex → ClassIndex → Coordinate → ℤ :=\n"
        "  ![" + (",\n    ").join(rows) + "]"
    )


def main():
    export = json.loads(EXPORT_PATH.read_text())
    root_check = json.loads(ROOT_CHECK_PATH.read_text())
    export_hash = sha256(EXPORT_PATH)
    assert root_check["export_sha256"] == export_hash
    assert root_check["lean_B167_sha256"] == sha256(ACTIVE_BRANDT_PATH)
    assert export["schema"] == "September06HomShellExport/v1"
    records = export["hom_lattices"]
    assert len(records) == 225

    hessians = [[None] * 15 for _ in range(15)]
    scaled_inverses = [[None] * 15 for _ in range(15)]
    hom_bases = [[None] * 15 for _ in range(15)]
    lattice_norms = [[None] * 15 for _ in range(15)]
    bounds = [[None] * 15 for _ in range(15)]
    norm_diagonal = [[1, 0, 0, 0], [0, 1, 0, 0],
                     [0, 0, 167, 0], [0, 0, 0, 167]]

    checks = {
        "all_hessians_symmetric": True,
        "all_HR_equal_167I": True,
        "all_lattice_norms_positive": True,
        "all_norm_factorizations": True,
        "all_hom_basis_determinants_nonzero": True,
        "all_scaled_inverse_diagonals_positive": True,
        "all_bounds_nonnegative": True,
        "all_bounds_strictly_exclude_next_integer": True,
    }

    for record in records:
        i, j = record["i"], record["j"]
        h = [[int(entry) for entry in row] for row in record["normalized_hessian"]]
        inverse = qmatrix(record["inverse_hessian"])
        r = int_matrix(matscale(Fraction(167), inverse))
        p = int_matrix(qmatrix(record["hom_ideal_basis_in_quaternion_1_i_j_k"]))
        n = as_int(q(record["hom_ideal_norm"]))
        b = [int(entry) for entry in record["coordinate_absolute_bounds"]]

        checks["all_hessians_symmetric"] &= h == transpose(h)
        checks["all_HR_equal_167I"] &= matmul(h, r) == identity(4, 167)
        checks["all_lattice_norms_positive"] &= n > 0
        checks["all_norm_factorizations"] &= (
            matscale(n, h) == matscale(2, matmul(matmul(p, norm_diagonal), transpose(p)))
        )
        checks["all_hom_basis_determinants_nonzero"] &= determinant(p) != 0
        checks["all_scaled_inverse_diagonals_positive"] &= all(r[k][k] > 0 for k in range(4))
        checks["all_bounds_nonnegative"] &= all(value >= 0 for value in b)
        checks["all_bounds_strictly_exclude_next_integer"] &= all(
            4 * r[k][k] < 167 * (b[k] + 1) ** 2 for k in range(4)
        )

        hessians[i][j] = h
        scaled_inverses[i][j] = r
        hom_bases[i][j] = p
        lattice_norms[i][j] = n
        bounds[i][j] = b

    assert all(checks.values()), checks
    assert all(item is not None for table in
               [hessians, scaled_inverses, hom_bases, lattice_norms, bounds]
               for row in table for item in row)

    blocks = [
        "/-",
        "Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.",
        "Released under Apache 2.0 license.",
        "-/",
        "import Mathlib.Data.Matrix.Basic",
        "import Mathlib.LinearAlgebra.Matrix.Determinant.Basic",
        "",
        "/-!",
        "# Exact Hom-lattice certificate data at p = 167",
        "",
        "Generated by `RHClose/verification/September06HomShellLeanData.py` from",
        "the independently generated Sage right-ideal export.  Matrix rows are",
        "basis vectors in quaternion coordinates `(1, i, j, k)`.  If `z` is a",
        "column of basis coefficients, its ambient coordinate column is `Pᵀ z`.",
        "No Brandt entry is used to define these tables.",
        "-/",
        "",
        "namespace RHClose.HomShellData167",
        "",
        "open Matrix",
        "",
        "abbrev ClassIndex := Fin 15",
        "abbrev Coordinate := Fin 4",
        "",
        "/-- Diagonal coefficients of the ambient reduced norm. -/",
        "def normWeight : Coordinate → ℤ := ![1, 1, 167, 167]",
        "",
        "/-- Ambient reduced norm for quaternion invariants `(-1, -167)`. -/",
        "def normDiagonal : Matrix Coordinate Coordinate ℤ :=",
        "  Matrix.diagonal normWeight",
        "",
        "/-- Integral normalized Hessian `H = 2 G / (N_i N_j)`. -/",
        lean_matrix_table("hessian", hessians),
        "",
        "/-- Integral scaled inverse `R = 167 H⁻¹`. -/",
        lean_matrix_table("scaledInverse", scaled_inverses),
        "",
        "/-- Hom-ideal basis matrix; each basis vector is one row. -/",
        lean_matrix_table("homBasis", hom_bases),
        "",
        "/-- Positive integral Hom-ideal norm `N_i N_j`. -/",
        lean_scalar_table("latticeNorm", lattice_norms),
        "",
        "/-- Exact coordinate bounds for the shell equation `zᵀ H z = 4`. -/",
        lean_bound_table("coordinateBound", bounds),
        "",
        "/-- Every stored Hessian is symmetric. -/",
        "set_option maxHeartbeats 2000000 in",
        "theorem hessian_symmetric :",
        "    ∀ i j, (hessian i j)ᵀ = hessian i j := by decide",
        "",
        "/-- The stored integer matrix is an inverse after scaling by 167. -/",
        "set_option maxHeartbeats 2000000 in",
        "theorem hessian_mul_scaledInverse :",
        "    ∀ i j, hessian i j * scaledInverse i j =",
        "      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by decide",
        "",
        "/-- Each Hom-ideal norm is strictly positive. -/",
        "theorem latticeNorm_pos : ∀ i j, 0 < latticeNorm i j := by decide",
        "",
        "/-- Exact quaternion norm factorization in the saved raw basis. -/",
        "set_option maxHeartbeats 2000000 in",
        "theorem hessian_basis_factorization :",
        "    ∀ i j, latticeNorm i j • hessian i j =",
        "      (2 : ℤ) • (homBasis i j * normDiagonal * (homBasis i j)ᵀ) := by decide",
        "",
        "/-- Every saved Hom basis is linearly independent over the integers. -/",
        "set_option maxHeartbeats 2000000 in",
        "theorem homBasis_det_ne_zero :",
        "    ∀ i j, Matrix.det (homBasis i j) ≠ 0 := by decide",
        "",
        "/-- Every diagonal entry of the scaled inverse is positive. -/",
        "theorem scaledInverse_diagonal_pos :",
        "    ∀ i j k, 0 < scaledInverse i j k k := by decide",
        "",
        "/-- Coordinate bounds are nonnegative integers. -/",
        "theorem coordinateBound_nonneg :",
        "    ∀ i j k, 0 ≤ coordinateBound i j k := by decide",
        "",
        "/-- The first integer outside each coordinate interval violates the inverse bound. -/",
        "theorem coordinateBound_tight :",
        "    ∀ i j k, 4 * scaledInverse i j k k <",
        "      167 * (coordinateBound i j k + 1) ^ 2 := by decide",
        "",
        "end RHClose.HomShellData167",
        "",
    ]
    LEAN_PATH.write_text("\n".join(blocks))

    receipt = {
        "schema": "September06HomShellLeanData/v1",
        "generator_path": str(SCRIPT_PATH),
        "generator_sha256": sha256(SCRIPT_PATH),
        "source_export_path": str(EXPORT_PATH),
        "source_export_sha256": export_hash,
        "root_crosscheck_path": str(ROOT_CHECK_PATH),
        "root_crosscheck_sha256": sha256(ROOT_CHECK_PATH),
        "active_brandt_path": str(ACTIVE_BRANDT_PATH),
        "active_brandt_sha256": sha256(ACTIVE_BRANDT_PATH),
        "generated_lean_path": str(LEAN_PATH),
        "generated_lean_sha256": sha256(LEAN_PATH),
        "public_names": [
            "normWeight", "normDiagonal", "hessian", "scaledInverse", "homBasis",
            "latticeNorm", "coordinateBound", "hessian_symmetric",
            "hessian_mul_scaledInverse", "latticeNorm_pos",
            "hessian_basis_factorization", "scaledInverse_diagonal_pos",
            "homBasis_det_ne_zero",
            "coordinateBound_nonneg", "coordinateBound_tight",
        ],
        "forms": len(records),
        "checks": checks,
        "lean_compilation": "not run",
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "generated_lean_bytes": LEAN_PATH.stat().st_size,
        "generated_lean_sha256": receipt["generated_lean_sha256"],
        "forms": len(records),
        "checks": checks,
        "public_names": receipt["public_names"],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
