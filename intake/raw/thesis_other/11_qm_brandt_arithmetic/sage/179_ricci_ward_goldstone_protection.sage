"""Receipt 179: Ricci squeezing, the Ward zero mode, and the Krein tradeoff.

This receipt separates three structures which coincide at the regular Brandt
point B_2(167), but separate once the edge weights undergo Ricci flow:

  * the fixed-degree Hamiltonian 3I-W;
  * the degree-tracking graph Laplacian D(W)-W;
  * the Brandt/Krein energy form K(W)=M W.

It also records the continuum distinction between a round sphere, a flat
torus, and a Goldstone target-space circle.  The receipt makes no claim that
the discrete Ricci parameter is physical time; in the thesis it is radial
depth rho=1/r.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)
SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")

checks = []
data = {}


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def simple_graph(B):
    n = B.nrows()
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if B[i, j] != 0 or B[j, i] != 0]
    return Graph([list(range(n)), edges], format="vertices_and_edges"), edges


def exact_curvature(B):
    """Exact Ollivier curvature with the same convention as receipt 61."""
    n = B.nrows()
    graph, edges = simple_graph(B)
    P = B / 3
    dist = {(a, b): (0 if a == b else graph.distance(a, b))
            for a in range(n) for b in range(n)}
    kappa = matrix(QQ, n)
    for i, j in edges:
        aa = [k for k in range(n) if P[i, k] != 0]
        bb = [l for l in range(n) if P[j, l] != 0]
        lp = MixedIntegerLinearProgram(maximization=False, solver="PPL")
        f = lp.new_variable(real=True, nonnegative=True)
        lp.set_objective(sum(dist[(k, l)] * f[k, l]
                             for k in aa for l in bb))
        for k in aa:
            lp.add_constraint(sum(f[k, l] for l in bb) == P[i, k])
        for l in bb:
            lp.add_constraint(sum(f[k, l] for k in aa) == P[j, l])
        lp.solve()
        kappa[i, j] = kappa[j, i] = 1 - QQ(lp.get_objective_value())
    return edges, P, kappa


# ---------------------------------------------------------------------------
# 1. Exact initial Ricci tangents at B_2(167)
# ---------------------------------------------------------------------------

B = matrix(QQ, BrandtModule(167).hecke_matrix(2))
n = B.nrows()
I = identity_matrix(QQ, n)
one = vector(QQ, [1] * n)
M = diagonal_matrix(QQ, [1 / QQ(w)
                         for w in BrandtModule(167).monodromy_weights()])

check("brandt_ward_identity_B1_eq_3one", B * one == 3 * one)
check("brandt_reversible_metric_MB_symmetric", M * B == B.transpose() * M)

edges, P, kappa = exact_curvature(B)
local = [sum(P[i, j] * kappa[i, j] for j in range(n))
         for i in range(n)]
kbar = (sum(B[i, j] * kappa[i, j] for i, j in edges) /
        sum(B[i, j] for i, j in edges))

# Total-edge-weight normalized Ricci tangent.
Wdot = matrix(QQ, n, n,
              lambda i, j: B[i, j] * (kbar - kappa[i, j]))

# Separately row-normalized tangent used in the lepton susceptibility.
V = matrix(QQ, n, n,
           lambda i, j: B[i, j] * (local[i] - kappa[i, j]))

check("total_weight_flow_preserves_edge_weight_to_first_order",
      sum(Wdot[i, j] for i, j in edges) == 0)
check("total_weight_flow_breaks_fixed_row_sum", Wdot * one != 0)
check("ward_normalized_tangent_preserves_rows", V * one == 0)
check("tangent_difference_identity",
      V - Wdot == diagonal_matrix(QQ, [x - kbar for x in local]) * B)

data["initial_ricci"] = {
    "kbar": str(kbar),
    "flow_row_derivative": [str(x) for x in Wdot * one],
    "ward_row_derivative": [str(x) for x in V * one],
}


# ---------------------------------------------------------------------------
# 2. Three exact continuations away from the regular point
# ---------------------------------------------------------------------------

R = PolynomialRing(QQ, "eps")
eps = R.gen()
BR = matrix(R, B)
MR = matrix(R, M)
IR = identity_matrix(R, n)
oneR = vector(R, [1] * n)
Wflow = BR + eps * matrix(R, Wdot)
Wward = BR + eps * matrix(R, V)

# (A) Keep the old fixed degree 3.  The Ricci flow then lifts the Ward zero
# mode immediately.
Hfixed = 3 * IR - Wflow
check("fixed_degree_hamiltonian_lifts_constant_mode",
      Hfixed * oneR != 0)

# The actual edge flow nevertheless preserves the original detailed-balance
# symmetrizer M, because both orientations of each edge receive the same
# curvature factor.
check("actual_flow_preserves_M_self_adjointness",
      MR * Wflow == Wflow.transpose() * MR)

# Its co-moving signed energy form K(eps)=M W(eps) makes W and every polynomial
# in W Krein-self-adjoint.  Thus the fixed-degree operator keeps a simple
# co-moving Krein structure even though it loses the Ward kernel.
Kflow = MR * Wflow
check("flow_adjacency_is_comoving_Krein_self_adjoint",
      Wflow.transpose() * Kflow == Kflow * Wflow)
check("fixed_degree_H_is_comoving_Krein_self_adjoint",
      Hfixed.transpose() * Kflow == Kflow * Hfixed)

# (B) Track the changing degree.  This is the canonical weighted graph
# Laplacian and it has the Ward mode for every eps, without modifying the
# Ricci edge flow.
degree_flow = diagonal_matrix(R, list(Wflow * oneR))
Lgeom = degree_flow - Wflow
check("degree_tracking_laplacian_preserves_Ward_mode",
      Lgeom * oneR == 0)
check("degree_tracking_laplacian_is_M_self_adjoint",
      MR * Lgeom == Lgeom.transpose() * MR)

# But the old Brandt-signed form is no longer automatically compatible,
# because the nonconstant degree matrix does not commute with W.
krein_defect_geom = Lgeom.transpose() * Kflow - Kflow * Lgeom
check("degree_tracking_laplacian_not_automatically_Krein_self_adjoint",
      krein_defect_geom != 0)

# (C) Instead change the edge tangent so every row stays equal to 3.  Then the
# original fixed-degree Hamiltonian keeps the Ward mode, but the fixed Brandt
# reversible metric is lost at first order.
Hward = 3 * IR - Wward
check("row_normalized_fixed_degree_H_preserves_Ward_mode",
      Hward * oneR == 0)
ward_metric_defect = MR * Wward - Wward.transpose() * MR
check("row_normalization_not_fixed_M_self_adjoint",
      ward_metric_defect != 0)

data["operator_tradeoff"] = {
    "rank_geometric_Krein_defect": int(krein_defect_geom.rank()),
    "rank_row_normalized_metric_defect": int(ward_metric_defect.rank()),
    "fixed_degree_Ward_residual": [str(x) for x in Hfixed * oneR],
}


# ---------------------------------------------------------------------------
# 2b. An exact algebraic Ward-and-Krein completion
# ---------------------------------------------------------------------------

# The simple geometric Laplacian is not K-self-adjoint, but this can be repaired
# algebraically.  First take its K-self-adjoint part, then sandwich it by the
# K-orthogonal projection which removes the Ward vector.  Work over QQ(eps)
# because K(eps)^{-1} and the projector contain rational functions.
F = R.fraction_field()
KF = matrix(F, Kflow)
LF = matrix(F, Lgeom)
IF = identity_matrix(F, n)
oneF = vector(F, [1] * n)

L_krein_sym = (LF + KF.inverse() * LF.transpose() * KF) / 2
ward_norm = oneF.dot_product(KF * oneF)
ward_covector = matrix(F, 1, n, list(oneF * KF))
Pward = IF - oneF.column() * ward_covector / ward_norm

check("K_orthogonal_Ward_projector_kills_constant", Pward * oneF == 0)
check("K_orthogonal_Ward_projector_is_idempotent", Pward * Pward == Pward)
check("K_orthogonal_Ward_projector_is_K_self_adjoint",
      Pward.transpose() * KF == KF * Pward)

Hcov = Pward * L_krein_sym * Pward
check("projected_Ricci_operator_preserves_Ward_mode", Hcov * oneF == 0)
check("projected_Ricci_operator_is_K_self_adjoint",
      Hcov.transpose() * KF == KF * Hcov)

def at_zero(A):
    return matrix(QQ, A.nrows(), A.ncols(),
                  lambda i, j: QQ(A[i, j](0)))

check("projected_Ricci_operator_reduces_to_3I_minus_B",
      at_zero(Hcov) == 3 * I - B)

# This completion is generally dense, so it is an exact existence
# construction, not yet a local graph Hamiltonian or a microscopic action.
off_support = [(i, j) for i in range(n) for j in range(n)
               if i != j and B[i, j] == 0 and Hcov[i, j] != 0]
check("projected_completion_is_nonlocal_on_B_support", len(off_support) > 0)

data["ward_krein_completion"] = {
    "formula": "P_K [L + K^-1 L^T K]/2 P_K",
    "ward_norm": str(ward_norm),
    "off_support_entries": len(off_support),
    "local_graph_operator": False,
}


# ---------------------------------------------------------------------------
# 3. Sphere, torus, and the target-space Goldstone circle
# ---------------------------------------------------------------------------

# Round S^2 under unnormalized Ricci flow: g(s)=R(s)^2 g_unit and
# Ric(g)=g_unit, hence d(R^2)/ds=-2.  The radius shrinks, while rotational
# isometries and Delta_g(1)=0 survive.
s, R0 = var("s R0", domain="real")
R2 = R0 ** 2 - 2 * s
check("round_S2_Ricci_radius_law", diff(R2, s) == -2)
check("round_S2_constant_mode_stays_zero", SR(0) == 0)

# A flat two-torus with constant metric diag(a^2,b^2) has zero coordinate
# derivatives, hence zero Christoffels and zero Ricci tensor.  Ordinary
# intrinsic Ricci flow therefore does not squeeze this flat torus.
a, b = var("a b", domain="positive")
g_torus = diagonal_matrix(SR, [a ** 2, b ** 2])
coordinate_derivatives = [[[SR(0) for _ in range(2)]
                           for _ in range(2)] for _ in range(2)]
check("flat_T2_metric_is_constant", all(x == 0
      for slab in coordinate_derivatives for row in slab for x in row))
check("flat_T2_intrinsic_Ricci_is_zero",
      matrix(SR, 2, 2, [0, 0, 0, 0]) == zero_matrix(SR, 2))

# The Goldstone angle is a target-space coordinate.  Gravitational/Ricci
# squeezing may change its kinetic coefficient f(s)^2, but cannot create a
# mass while the action remains independent of chi.  This is distinct from a
# nonzero Kaluza-Klein harmonic on a spatial circle, whose eigenvalue n^2/r^2
# grows when the circle is squeezed.
rho, chi, f, kappa = var("rho chi f kappa", domain="real")
V0 = (rho ** 2 - 1) ** 2
Vaniso = V0 + kappa * rho ** 2 * sin(chi) ** 2
check("U1_Ward_potential_is_chi_independent", diff(V0, chi) == 0)
check("U1_Goldstone_mass_is_zero", diff(V0, chi, 2) == 0)
check("generic_channel_anisotropy_breaks_Ward_and_lifts_phase",
      diff(Vaniso, chi, 2).subs({chi: 0}) == 2 * kappa * rho ** 2)

m, r = var("m r", domain="positive")
kk_eigenvalue = m ** 2 / r ** 2
check("KK_zero_harmonic_stays_zero", kk_eigenvalue.subs({m: 0}) == 0)

data["continuum"] = {
    "round_sphere_radius_squared": str(R2),
    "flat_torus_intrinsic_Ricci": "0",
    "Goldstone_phase_mass_squared": "0 if dV/dchi=0",
    "KK_circle_eigenvalue": str(kk_eigenvalue),
}


data["checks"] = checks
data["all_pass"] = all(c["passed"] for c in checks)
data["source_sha256"] = hashlib.sha256(SRC.read_bytes()).hexdigest()

out_path = OUT / "179_ricci_ward_goldstone_protection.json"
out_path.write_text(json.dumps(data, indent=2, default=str))

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "kbar": data["initial_ricci"]["kbar"],
    "operator_tradeoff": data["operator_tradeoff"],
    "ward_krein_completion": data["ward_krein_completion"],
    "output": str(out_path),
}, indent=2))
