"""Exact Hecke intertwiner: signed Kohnen plus space to golden Brandt block.

Reuses receipt 346's PARI Kohnen construction and the actual BrandtModule(167).
It checks one rational 2x2 map intertwines T(q^2) on the Kohnen supplier
with T_q on the Brandt golden block for q=3,5,7,11,13.  This is finite
Hecke algebra, not a Petersson/Neron-Tate metric identification or RH limit.
"""

from sage.all import *
from pathlib import Path
import json


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "362_kohnen_brandt_hecke_intertwiner_167.json"
P = 167
primes = [3, 5, 7, 11, 13]

module = BrandtModule(P)
H = module.dimension()
B2 = matrix(QQ, module.hecke_matrix(2))
I = identity_matrix(QQ, H)
golden = (B2 * B2 + B2 - I).right_kernel()
assert golden.dimension() == 2
U = matrix(QQ, golden.basis()).transpose()

def restriction(q):
    B = matrix(QQ, module.hecke_matrix(q))
    A = matrix(QQ, [golden.coordinate_vector(B * v)
                    for v in golden.basis()]).transpose()
    assert B * U == U * A
    return A

brandt = {q: restriction(q) for q in primes}
brandt[2] = restriction(2)
brandt[P] = restriction(P)
assert brandt[P] == -identity_matrix(QQ, 2)
weights = [QQ(w) for w in module.monodromy_weights()]
ambient_metric = diagonal_matrix(QQ, [1 / w for w in weights])
brandt_metric = U.transpose() * ambient_metric * U
assert all(brandt[q].transpose() * brandt_metric ==
           brandt_metric * brandt[q] for q in primes)

gp.eval("default(parisize,2000000000); default(realprecision,30);")
gp.eval("mfh=mfinit([668,3/2],1); Kb=mfkohnenbasis(mfh); d=matsize(Kb)[2];")
gp.eval("G=vector(d,i,mflinear(mfh,Kb[,i])); KtK=Kb~*Kb;")
gp.eval("hmat(m)={my(M=matrix(d,d),w,z);for(i=1,d,w=mftobasis(mfh,mfhecke(mfh,G[i],m));z=matsolve(KtK,Kb~*w);for(r=1,d,M[r,i]=z[r]));M;};")
gp.eval("M3=hmat(9); V=matker(M3*M3+M3-matid(d)); k=matsize(V)[2]; A3=matinverseimage(V,M3*V);")
assert int(gp.eval("k")) == 2
kohnen = {3: matrix(QQ, gp("A3").sage())}
for q in primes[1:]:
    gp.eval("TV=matrix(d,k);for(j=1,k,w=mftobasis(mfh,mfhecke(mfh,mflinear(mfh,Kb*V[,j]),%d));z=matsolve(KtK,Kb~*w);for(r=1,d,TV[r,j]=z[r]));A=matinverseimage(V,TV);" % (q*q))
    assert bool(int(gp.eval("V*A==TV")))
    kohnen[q] = matrix(QQ, gp("A").sage())

assert kohnen[3].charpoly() == brandt[3].charpoly()
for q in primes:
    assert kohnen[q].charpoly() == brandt[q].charpoly()

matrix_units = []
for i in range(2):
    for j in range(2):
        E = zero_matrix(QQ, 2)
        E[i,j] = 1
        matrix_units.append(E)
constraints = []
for q in primes:
    block = matrix(QQ, [(brandt[q] * E - E * kohnen[q]).list()
                        for E in matrix_units]).transpose()
    constraints.extend(block.rows())
constraint_matrix = matrix(QQ, constraints)
kernel = constraint_matrix.right_kernel()
assert kernel.dimension() == 2
S = next(matrix(QQ, 2, 2, row) for row in kernel.basis()
         if matrix(QQ, 2, 2, row).det() != 0)
for q in primes:
    assert brandt[q] * S == S * kohnen[q]
assert brandt[2] * S == S * (-kohnen[3] - identity_matrix(QQ, 2))
kohnen_pullback_metric = S.transpose() * brandt_metric * S
assert all(kohnen[q].transpose() * kohnen_pullback_metric ==
           kohnen_pullback_metric * kohnen[q] for q in primes)

def entries(M):
    return [[str(M[i,j]) for j in range(M.ncols())]
            for i in range(M.nrows())]

result = {
    "level": int(P),
    "brandt_dimension": int(H),
    "kohnen_plus_dimension": int(gp.eval("d")),
    "golden_dimension": int(golden.dimension()),
    "intertwiner_space_dimension": int(kernel.dimension()),
    "intertwiner": entries(S),
    "intertwiner_determinant": str(S.det()),
    "brandt_reciprocal_eichler_metric": entries(brandt_metric),
    "kohnen_pullback_of_brandt_metric": entries(kohnen_pullback_metric),
    "prime_actions": {str(q): {"brandt_Tq": entries(brandt[q]),
                               "kohnen_Tq_squared": entries(kohnen[q])}
                      for q in primes},
    "endpoint_on_brandt": entries(brandt[P]),
    "status": "exact finite rational Hecke intertwiner; no pairing normalization or cofinal limit",
}
out.write_text(json.dumps(result, indent=2, default=str) + "\n")
print(json.dumps(result, indent=2, default=str))
