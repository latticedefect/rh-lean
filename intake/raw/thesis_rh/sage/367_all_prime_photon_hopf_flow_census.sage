"""Exact fixed-generator photon/Hopf centering census at prime levels <1000.

For each supersingular Brandt module at P>2, B2 has nonnegative entries,
row sum 3, and is reversible for the monodromy weights. Connectedness and
rank give a simple photon. The symmetric normalized B2 is similar to B2,
so all its real eigenvalues lie in [-3,3]. Consequently the fixed step 1/4
filter tends to the normalized photon projector, whose complement gives
weighted class covariance. This is not an evolving Ricci curvature flow.
"""

from sage.all import *
from pathlib import Path
import json

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "367_all_prime_photon_hopf_flow_census.json"
census = source.parent.parent.parent / "11_qm_brandt_arithmetic" / "sage" / "_out" / "134b_golden_fenceposts_to_1000.json"
golden_levels = set(json.loads(census.read_text())["golden"])

rows = []
for P in prime_range(5, 1000):
    module = BrandtModule(P)
    n = module.dimension()
    B = matrix(QQ, module.hecke_matrix(2))
    w = vector(QQ, module.monodromy_weights())
    D = diagonal_matrix(QQ, w)
    I = identity_matrix(QQ, n)
    one = vector(QQ, [1]*n)
    H = (3*I-B)*D
    u = D.inverse()*one
    assert all(x > 0 for x in w)
    assert all(B[i,j] >= 0 for i in range(n) for j in range(n))
    assert B*one == 3*one
    assert H == H.transpose() and H*u == 0
    assert H.rank() == n-1
    edges = [(i,j) for i in range(n) for j in range(i+1,n)
             if B[i,j] != 0 or B[j,i] != 0]
    graph = Graph(n)
    graph.add_edges(edges)
    assert graph.is_connected()
    rho = vector(QQ, [1/x for x in w])
    mass = sum(rho)
    C = mass*diagonal_matrix(QQ,rho)-rho.column()*rho.row()
    assert C*one == 0 and C.rank() == n-1
    g = (B*B+B-I).right_kernel().dimension()
    assert (g > 0) == (int(P) in golden_levels)
    rows.append({
        "level": int(P), "dimension": int(n),
        "golden_dimension": int(g),
        "photon_mass": str(mass),
        "nonunit_weights": int(sum(x != 1 for x in w)),
        "flow_generator_rank": int(H.rank()),
        "covariance_rank": int(C.rank()),
    })
    if len(rows) % 25 == 0:
        print("checked",len(rows),"prime levels, through",P,flush=True)

payload = {
    "range": "prime levels 5 <= P < 1000",
    "levels_checked": len(rows),
    "strict_golden_levels": sorted(golden_levels),
    "universal_checked_conditions": [
        "B2 nonnegative with B2*1=3*1",
        "H=(3I-B2)D symmetric, rank H-1, photon D^-1*1 in kernel",
        "underlying off-diagonal graph connected",
        "class covariance C=m diag(1/w)-(1/w)(1/w)^T has rank H-1 and kills constants",
    ],
    "deduction": (
        "S=D^-1/2 B2 D^1/2 is symmetric and similar to nonnegative row-sum-3 B2. "
        "Its spectrum is real in [-3,3], with 3 simple. Thus "
        "(I-(3I-S)/4)^k tends to the projector onto D^-1/2*1; "
        "the complementary limit is Hopf-horizontal class covariance."
    ),
    "boundary": "fixed-generator spectral flow only; no evolving Ollivier/Chern-Ricci flow, horizon transfer, or RH proof",
    "levels": rows,
}
out.write_text(json.dumps(payload,indent=2,default=str)+"\n")
print("checked",len(rows),"prime levels; golden",sorted(golden_levels))
print("wrote",out)
