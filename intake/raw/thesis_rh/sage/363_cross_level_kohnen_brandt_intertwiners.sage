"""Exact finite Kohnen-to-Brandt Hecke intertwiner checks beyond P=167.

The strict T2-golden Brandt space is compared with the T(9)-selected
Kohnen plus-space supplier. This is a Hecke comparison only; the positive-root
arithmetic branch uses central toric data rather than signed Heegner heights.
"""

from sage.all import *
from pathlib import Path
import json
import sys


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "363_cross_level_kohnen_brandt_intertwiners.jsonl"
levels = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else [23, 67, 107, 383]
primes = [3, 5, 7]


def entries(M):
    return [[str(M[i, j]) for j in range(M.ncols())]
            for i in range(M.nrows())]


def restriction(module, space, q):
    B = matrix(QQ, module.hecke_matrix(q))
    U = matrix(QQ, space.basis()).transpose()
    A = matrix(QQ, [space.coordinate_vector(B * v)
                    for v in space.basis()]).transpose()
    assert B * U == U * A
    return A


def matrix_poly_gp(poly, name):
    coeffs = poly.list()
    terms = []
    for j, c in enumerate(coeffs):
        if c == 0:
            continue
        terms.append("(%s)*%s" % (str(c),
                     "matid(d)" if j == 0 else name if j == 1
                     else "(%s^%d)" % (name, j)))
    return "+".join(terms)


def run_level(P):
    module = BrandtModule(P)
    H = module.dimension()
    B2 = matrix(QQ, module.hecke_matrix(2))
    golden = (B2 * B2 + B2 - identity_matrix(QQ, H)).right_kernel()
    g = golden.dimension()
    teeth = [3, 5, 7, 11] if P == 199 else primes
    record = {"level": int(P), "brandt_dimension": int(H),
              "golden_dimension": int(g),
              "tested_primes": [int(q) for q in teeth]}
    assert g > 0
    brandt = {q: restriction(module, golden, q) for q in teeth}
    record["brandt_charpolys"] = {str(q): str(brandt[q].charpoly()) for q in teeth}
    record["brandt_endpoint"] = entries(restriction(module, golden, P))
    gp.eval("mfh=mfinit([%d,3/2],1); Kb=mfkohnenbasis(mfh); d=matsize(Kb)[2];" % (4*P))
    d = int(gp.eval("d"))
    record["kohnen_plus_dimension"] = d
    if d == 0:
        record["status"] = "no Kohnen plus cusp supplier"
        return record
    gp.eval("G=vector(d,i,mflinear(mfh,Kb[,i])); KtK=Kb~*Kb;")
    gp.eval("hmat(m)={my(M=matrix(d,d),w,z);for(i=1,d,w=mftobasis(mfh,mfhecke(mfh,G[i],m));z=matsolve(KtK,Kb~*w);for(r=1,d,M[r,i]=z[r]));M;};")
    gp.eval("M3=hmat(9); V=matker(%s); k=matsize(V)[2];" % matrix_poly_gp(brandt[3].charpoly(), "M3"))
    k = int(gp.eval("k"))
    print("P=%d T(9) complete, selected dimension=%d" % (P,k),flush=True)
    record["kohnen_selected_dimension"] = k
    if k != g:
        record["status"] = "T(9) polynomial selects a different-dimensional Kohnen supplier"
        return record
    kohnen = {3: matrix(QQ, gp("matinverseimage(V,M3*V)").sage())}
    for q in teeth[1:]:
        gp.eval("TV=matrix(d,k);for(j=1,k,w=mftobasis(mfh,mfhecke(mfh,mflinear(mfh,Kb*V[,j]),%d));z=matsolve(KtK,Kb~*w);for(r=1,d,TV[r,j]=z[r]));A=matinverseimage(V,TV);" % (q*q))
        if not bool(int(gp.eval("V*A==TV"))):
            record["status"] = "selected Kohnen supplier not invariant under T(%d)" % (q*q)
            return record
        kohnen[q] = matrix(QQ, gp("A").sage())
        print("P=%d T(%d) complete" % (P,q*q),flush=True)
    record["kohnen_charpolys"] = {str(q): str(kohnen[q].charpoly()) for q in teeth}
    units = []
    for i in range(g):
        for j in range(g):
            E = zero_matrix(QQ, g)
            E[i,j] = 1
            units.append(E)
    rows = []
    for q in teeth:
        block = matrix(QQ, [(brandt[q]*E-E*kohnen[q]).list()
                            for E in units]).transpose()
        rows.extend(block.rows())
    hom = matrix(QQ, rows).right_kernel()
    record["intertwiner_space_dimension"] = int(hom.dimension())
    candidates = [identity_matrix(QQ, g)]
    candidates += [matrix(QQ, g, g, v) for v in hom.basis()]
    candidates += [matrix(QQ, g, g, v+w)
                   for v in hom.basis() for w in hom.basis()]
    S = next((C for C in candidates
              if C.det() != 0 and all(brandt[q]*C == C*kohnen[q]
                                      for q in teeth)), None)
    if S is None:
        record["status"] = "no invertible rational intertwiner for tested primes"
        return record
    assert all(brandt[q]*S == S*kohnen[q] for q in teeth)
    U = matrix(QQ, golden.basis()).transpose()
    D = diagonal_matrix(QQ, [1/QQ(w) for w in module.monodromy_weights()])
    G_B = U.transpose()*D*U
    assert all(brandt[q].transpose()*G_B == G_B*brandt[q] for q in teeth)
    record.update({
        "status": "exact finite rational intertwiner",
        "intertwiner": entries(S),
        "brandt_metric": entries(G_B),
        "pullback_metric": entries(S.transpose()*G_B*S),
        "brandt_actions": {str(q): entries(brandt[q]) for q in teeth},
        "kohnen_actions": {str(q): entries(kohnen[q]) for q in teeth},
    })
    return record


gp.eval("default(parisize,2000000000);")
with out.open("a") as handle:
    for P in levels:
        print("P=%d starting" % P, flush=True)
        result = run_level(P)
        handle.write(json.dumps(result, sort_keys=True, default=str) + "\n")
        handle.flush()
        print("P=%d %s" % (P, result["status"]), flush=True)
print("wrote", out)

# The JSONL retains rerun history; this file contains the newest record per
# level, so an exploratory attempt cannot be mistaken for the settled result.
latest = {}
for line in out.read_text().splitlines():
    record = json.loads(line)
    latest[int(record["level"])] = record
summary = out.with_name("363_cross_level_kohnen_brandt_intertwiners_latest.json")
summary.write_text(json.dumps({"levels": [latest[P] for P in sorted(latest)],
                               "source_log": str(out)},
                              indent=2, default=str) + "\n")
print("wrote", summary)
