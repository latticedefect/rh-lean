"""Exact Brandt golden-block matrices for all 11 strict levels below 1000.

The levels are receipt 134b's x^2+x-1 census. This is the Brandt side of
the automorphic comparison; no Kohnen or arithmetic height claim is made.
"""

from sage.all import *
from pathlib import Path
import json


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "364_strict_golden_brandt_matrix_census.json"
census = (source.parent.parent.parent / "11_qm_brandt_arithmetic" / "sage" /
          "_out" / "134b_golden_fenceposts_to_1000.json")
levels = [int(p) for p in json.loads(census.read_text())["golden"]]
assert len(levels) == 11 and all(P < 1000 for P in levels)
teeth = [3, 5, 7, 11]


def entries(M):
    return [[str(M[i,j]) for j in range(M.ncols())]
            for i in range(M.nrows())]


rows = []
for P in levels:
    module = BrandtModule(P)
    H = module.dimension()
    B2 = matrix(QQ, module.hecke_matrix(2))
    golden = (B2*B2+B2-identity_matrix(QQ,H)).right_kernel()
    assert golden.dimension() > 0
    U = matrix(QQ,golden.basis()).transpose()
    D = diagonal_matrix(QQ,[1/QQ(w) for w in module.monodromy_weights()])
    gram = U.transpose()*D*U
    actions = {}
    for q in [2]+teeth+[P]:
        B = matrix(QQ,module.hecke_matrix(q))
        A = matrix(QQ,[golden.coordinate_vector(B*v)
                       for v in golden.basis()]).transpose()
        assert B*U == U*A
        assert A.transpose()*gram == gram*A
        actions[q] = A
    assert actions[P] in (identity_matrix(QQ,golden.dimension()),
                          -identity_matrix(QQ,golden.dimension()))
    if P == 251:
        assert actions[3]*actions[3]+actions[3] == (
            identity_matrix(QQ,golden.dimension())-actions[2])
    affine = None
    if golden.dimension() == 2:
        span = matrix(QQ,[identity_matrix(QQ,2).list(),actions[2].list()]).transpose()
        affine = {}
        for q in teeth:
            coeff = span.solve_right(vector(QQ,actions[q].list()))
            assert actions[q] == coeff[0]*identity_matrix(QQ,2)+coeff[1]*actions[2]
            affine[str(q)] = [str(coeff[0]),str(coeff[1])]
    rows.append({
        "level": int(P),
        "brandt_dimension": int(H),
        "golden_dimension": int(golden.dimension()),
        "gram": entries(gram),
        "endpoint_sign": int(1 if actions[P][0,0] == 1 else -1),
        "actions": {str(q): entries(actions[q]) for q in [2]+teeth},
        "charpolys": {str(q): str(actions[q].charpoly()) for q in [2]+teeth},
        "affine_in_T2": affine,
        "p251_relation": "T3^2+T3=I-T2" if P == 251 else None,
    })
    print("P=%d H=%d golden=%d endpoint=%+d" %
          (P,H,golden.dimension(),rows[-1]["endpoint_sign"]),flush=True)

out.write_text(json.dumps({"source_census":str(census),"levels":rows,
                           "status":"exact rational Brandt census only"},
                          indent=2,default=str)+"\n")
print("wrote",out)
