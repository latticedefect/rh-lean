r"""
73_golden_operator_on_the_cascade.sage

A canonical form of the fold, replacing the eigenplane scan of receipt 72.

If C is the Coxeter element (order 30), then M = C^6 + C^-6 has eigenvalues
2 cos(2 pi m/5), i.e. 1/phi and -phi -- so M satisfies

        M^2 + M - I = 0,

which is EXACTLY the orbit-a polynomial T^2 + T - 1 of B_2(167).
M is an integer matrix, preserves the lattice, and its two eigenspaces are the
parallel and perpendicular spaces of the fold. So the fold is the eigenspace
splitting of a golden operator, not a choice of projection.

  1. E_8      : build M, check M^2 + M - I = 0 EXACTLY over Z, eigenvalues, and
                that its eigenspaces reproduce trace 2 / product 4/5.
  2. E_8+E_8  : same, by direct sum.
  3. D_16^+   : build M the same way. Does M^2 + M - I = 0? If not, the golden
                operator does not exist there and the fold cannot be defined.

2026-09-04.
"""

import json
from itertools import product as iproduct
out = {}
prec = 140
C = ComplexField(prec); R = RealField(prec)

def refl(v, n):
    M = identity_matrix(QQ, n)
    for i in range(n):
        e = vector(QQ, [1 if k == i else 0 for k in range(n)])
        M[:, i] = (e - 2 * v.dot_product(e) / v.dot_product(v) * v).column()
    return M

def coxeter(simples, n):
    M = identity_matrix(QQ, n)
    for v in simples:
        M = M * refl(v, n)
    return M

def golden_operator(Cox, n):
    return Cox**6 + Cox**(-6)

def report(name, Cox, n, roots):
    print("=== %s ===" % name)
    h = min(k for k in range(1, 80) if Cox**k == identity_matrix(QQ, n))
    print("  Coxeter order            :", h)
    M = golden_operator(Cox, n)
    G = M * M + M - identity_matrix(QQ, n)
    ok = (G == 0)
    print("  M = C^6 + C^-6 integral  :", all(x in ZZ for x in M.list()))
    print("  M^2 + M - I = 0 EXACTLY  :", ok)
    if not ok:
        print("  residual max |entry|     :", max(abs(x) for x in G.list()))
        print("  minimal polynomial of M  :", M.minpoly().factor())
        return {'name': name, 'golden_operator': False, 'minpoly': str(M.minpoly().factor())}
    print("  charpoly of M            :", M.charpoly().factor())
    ev = M.change_ring(RDF).eigenvalues()
    pos = sum(1 for e in ev if e.real() > 0); neg = len(ev) - pos
    print("  eigenvalue multiplicities: 1/phi x %d , -phi x %d" % (pos, neg))
    # projector onto the 1/phi eigenspace, exactly:
    # eigenvalues are 1/phi and -phi, and 1/phi - (-phi) = sqrt5, so
    #     P = (M + phi I) / sqrt5
    phi = (1 + R(5).sqrt()) / 2
    Mr = M.change_ring(R)
    P = (Mr + phi * identity_matrix(R, n)) / R(5).sqrt()
    print("  P idempotent |P^2-P|     :", R((P * P - P).norm()).str(digits=3))
    print("  P symmetric  |P-P^T|     :", R((P - P.transpose()).norm()).str(digits=3))
    print("  parallel rank            :", R(P.trace()).str(digits=8))
    Pp = identity_matrix(R, n) - P
    tr, nm = [], []
    for r in roots:
        rr = vector(R, r)
        xp = (P * rr).norm()**2; xq = (Pp * rr).norm()**2
        tr.append(xp + xq); nm.append(xp * xq)
    print("  trace   [%s, %s]" % (min(tr).str(digits=12), max(tr).str(digits=12)))
    print("  product [%s, %s]" % (min(nm).str(digits=12), max(nm).str(digits=12)))
    const = (max(nm) - min(nm)) < R(10)**-25
    print("  product CONSTANT         :", const, "   value :", min(nm).str(digits=15))
    return {'name': name, 'golden_operator': True, 'rank': int(round(float(R(P.trace())))),
            'product': min(nm).str(digits=20), 'constant': bool(const)}

# ------------------------------------------------------------------ E_8
r8 = []
for i in range(8):
    for j in range(i + 1, 8):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0] * 8; v[i] = si; v[j] = sj
                r8.append(vector(QQ, v))
for sg in iproduct([1, -1], repeat=8):
    if prod(sg) == 1:
        r8.append(vector(QQ, [s / 2 for s in sg]))
s8 = [vector(QQ, [1, -1, -1, -1, -1, -1, -1, 1]) / 2, vector(QQ, [1, 1, 0, 0, 0, 0, 0, 0])]
for k in range(6):
    v = [0] * 8; v[k] = -1; v[k + 1] = 1
    s8.append(vector(QQ, v))
C8 = coxeter(s8, 8)
out['E8'] = report("d = 8 : E_8", C8, 8, r8)

# ------------------------------------------------------------ E_8 + E_8
print()
C16a = block_diagonal_matrix(C8, C8)
r16a = [vector(QQ, list(r) + [0] * 8) for r in r8] + [vector(QQ, [0] * 8 + list(r)) for r in r8]
out['E8E8'] = report("d = 16 : E_8 + E_8", C16a, 16, r16a)

# ---------------------------------------------------------------- D_16^+
print()
r16b = []
for i in range(16):
    for j in range(i + 1, 16):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0] * 16; v[i] = si; v[j] = sj
                r16b.append(vector(QQ, v))
s16 = []
for k in range(15):
    v = [0] * 16; v[k] = 1; v[k + 1] = -1
    s16.append(vector(QQ, v))
v = [0] * 16; v[14] = 1; v[15] = 1
s16.append(vector(QQ, v))
C16b = coxeter(s16, 16)
out['D16'] = report("d = 16 : D_16^+", C16b, 16, r16b)

print()
print("=== verdict ===")
print("  E_8        golden operator exists :", out['E8']['golden_operator'])
print("  E_8 + E_8  golden operator exists :", out['E8E8']['golden_operator'])
print("  D_16^+     golden operator exists :", out['D16']['golden_operator'])

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/73_golden_operator_on_the_cascade.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
