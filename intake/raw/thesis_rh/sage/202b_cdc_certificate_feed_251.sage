"""
202b_cdc_certificate_feed_251.sage — 2026-07-10

The 202 certificate feed at p = 251 (the golden-shelf prime): Eichler
weights recovered by BFS from B_2's support (receipt 124's method), block
anatomy, cycle double cover at the fixed seed, the four checks, Lean
literal strings dumped.

Output: _out/202b_cdc_certificate_feed_251.json
"""
import json, os
from collections import defaultdict, Counter

set_random_seed(167)
F8 = VectorSpace(GF(2), 3)
ZERO3 = F8.zero()
OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUTDIR, exist_ok=True)

P = 251
B = BrandtModule(P).hecke_matrix(2)
n = B.nrows()

# ---- Eichler weights by BFS from the Eichler relation B*D = D*B^T ----
# w_j/w_i = B[i,j]/B[j,i] on edges of the support; w=1 at a generic class.
w = [None] * n
# find a class with all-1 row/col interactions to anchor... anchor at any
# vertex, scale so min weight is 1 with integer weights in {1,2,3}.
w[0] = QQ(1)
queue = [0]
seen = {0}
while queue:
    i = queue.pop()
    for j in range(n):
        if j == i or j in seen:
            continue
        if B[i, j] != 0 and B[j, i] != 0:
            # Eichler B*D = D*B^T: B[i,j]*w_j = w_i*B[j,i]
            w[j] = w[i] * QQ(B[j, i]) / QQ(B[i, j])
            seen.add(j)
            queue.append(j)
scale = 1 / min(x for x in w)
weights = [x * scale for x in w]
assert all(x in (1, 2, 3) for x in weights), weights
mass = sum(1 / x for x in weights)
weight_counter = dict(Counter([int(x) for x in weights]))

# ---- block construction ----
mult_all = {}
for i in range(n):
    for j in range(i + 1, n):
        m = int(max(B[i, j], B[j, i]))
        if m > 0:
            mult_all[(i, j)] = m
loops = {i: int(B[i, i]) for i in range(n) if B[i, i] > 0}

# bridges + largest block (201's method)
edges_all = {}
eid = 0
for (u, v), m in mult_all.items():
    for _ in range(m):
        edges_all[eid] = (u, v)
        eid += 1


def bridges_of(es):
    adj = defaultdict(list)
    for e, (u, v) in es.items():
        adj[u].append((v, e))
        adj[v].append((u, e))

    def reach(a, b, skip):
        seen_, st = {a}, [a]
        while st:
            c = st.pop()
            if c == b:
                return True
            for (d, e) in adj[c]:
                if e != skip and d not in seen_:
                    seen_.add(d)
                    st.append(d)
        return False
    return [e for e, (u, v) in es.items() if u != v and not reach(u, v, e)]


brs = bridges_of(edges_all)
kept = {e: uv for e, uv in edges_all.items() if e not in brs}
adj = defaultdict(set)
for (u, v) in kept.values():
    adj[u].add(v)
    adj[v].add(u)
seen_v = set()
comps = []
for v0 in list(adj.keys()):
    if v0 in seen_v:
        continue
    comp, st = {v0}, [v0]
    seen_v.add(v0)
    while st:
        c = st.pop()
        for dd in adj[c]:
            if dd not in seen_v:
                seen_v.add(dd)
                comp.add(dd)
                st.append(dd)
    comps.append(comp)
comps.sort(key=lambda c: -sum(1 for (u, v) in kept.values() if u in c))
big = comps[0]
block_mult = {}
for (u, v) in kept.values():
    if u in big:
        key = (min(u, v), max(u, v))
        block_mult[key] = block_mult.get(key, 0) + 1
block_edges = []
for (u, v), m in sorted(block_mult.items()):
    for _ in range(m):
        block_edges.append((u, v))
m0 = len(block_edges)
block_verts = sorted(big)
V = len(block_verts)

# ---- reduction + construction (202's pipeline) ----
work = {k: block_edges[k] for k in range(m0)}
expansion = {k: [k] for k in range(m0)}
next_eid = m0
pre_faces = []
from itertools import combinations


def degrees(wk):
    deg = {}
    for (u, v) in wk.values():
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    return deg


def is_bridgeless(wk):
    a2 = defaultdict(list)
    for e, (u, v) in wk.items():
        a2[u].append((v, e))
        a2[v].append((u, e))

    def reach(a, b, skip):
        s_, st = {a}, [a]
        while st:
            c = st.pop()
            if c == b:
                return True
            for (d, e) in a2[c]:
                if e != skip and d not in s_:
                    s_.add(d)
                    st.append(d)
        return False
    for e, (u, v) in wk.items():
        if u != v and not reach(u, v, e):
            return False
    return True


while True:
    if not work:
        break
    deg = degrees(work)
    v2 = [v for v, d in deg.items() if d == 2]
    if v2:
        v = v2[0]
        inc = [e for e, (a, b) in work.items() if v in (a, b)]
        e1, e2 = inc
        a = work[e1][0] if work[e1][1] == v else work[e1][1]
        b = work[e2][0] if work[e2][1] == v else work[e2][1]
        exp = expansion[e1] + expansion[e2]
        for e in inc:
            del work[e], expansion[e]
        if a == b:
            pre_faces.append(list(exp))
            pre_faces.append(list(exp))
        else:
            work[next_eid] = (min(a, b), max(a, b))
            expansion[next_eid] = exp
            next_eid += 1
        continue
    v4 = [v for v, d in deg.items() if d >= 4]
    if v4:
        v = v4[0]
        inc = [e for e, (a, b) in work.items() if v in (a, b)]
        done = False
        for pair in combinations(inc, 2):
            trial = {k: tuple(val) for k, val in work.items()}
            newv = ("s%d" % next_eid)
            for e in pair:
                (a, b) = trial[e]
                trial[e] = (newv, a if b == v else b)
            trial[next_eid] = (v, newv)
            if is_bridgeless(trial):
                for e in pair:
                    (a, b) = work[e]
                    other = a if b == v else b
                    work[e] = (newv, other)
                work[next_eid] = (v, newv)
                expansion[next_eid] = []
                next_eid += 1
                done = True
                break
        assert done
        continue
    break

lifted = []
if work:
    deg = degrees(work)
    assert all(d == 3 for d in deg.values()) and is_bridgeless(work)
    eids = sorted(work.keys())
    edges = [work[k] for k in eids]
    verts = sorted(deg.keys(), key=str)
    A = matrix(GF(2), len(verts), len(edges))
    vidx = {v: i for i, v in enumerate(verts)}
    for k, (u, v) in enumerate(edges):
        A[vidx[u], k] += 1
        A[vidx[v], k] += 1
    Kmat = A.right_kernel().basis_matrix()
    kdim, mm = Kmat.nrows(), Kmat.ncols()
    f = None
    for _ in range(6000):
        c1 = random_vector(GF(2), kdim) * Kmat
        c2 = random_vector(GF(2), kdim) * Kmat
        Rr = [e for e in range(mm) if c1[e] == 0 and c2[e] == 0]
        if not Rr:
            c3 = vector(GF(2), mm)
        else:
            KR = Kmat.matrix_from_columns(Rr).transpose()
            try:
                y = KR.solve_right(vector(GF(2), [1] * len(Rr)))
            except ValueError:
                continue
        # (fallthrough)
            c3 = y * Kmat
        if Rr:
            c3 = y * Kmat
        cand = [F8([c1[e], c2[e], c3[e]]) for e in range(mm)]
        if all(fe != ZERO3 for fe in cand):
            f = cand
            break
    assert f is not None
    inc = {v: [] for v in verts}
    for k, (u, v) in enumerate(edges):
        inc[u].append(k)
        inc[v].append(k)
    g = {}
    for v in verts:
        a, b, c = sorted(inc[v])
        g[(v, a)] = ZERO3
        g[(v, b)] = f[a]
        g[(v, c)] = ZERO3
    d = [g[(edges[k][0], k)] + g[(edges[k][1], k)] for k in range(mm)]
    nvar = 3 * len(verts) + mm
    Mrows, rhs = [], []
    for k, (u, v) in enumerate(edges):
        for bit in range(3):
            row = [GF(2)(0)] * nvar
            row[3 * vidx[u] + bit] += 1
            row[3 * vidx[v] + bit] += 1
            row[3 * len(verts) + k] = f[k][bit]
            Mrows.append(row)
            rhs.append(d[k][bit])
    sol = matrix(GF(2), Mrows).solve_right(vector(GF(2), rhs))
    t = {v: F8([sol[3 * vidx[v] + b] for b in range(3)]) for v in verts}
    Pset = []
    for k, (u, v) in enumerate(edges):
        Su = frozenset([tuple(t[u] + g[(u, k)]),
                        tuple(t[u] + g[(u, k)] + f[k])])
        Pset.append(Su)
    for s in F8:
        Ms = [k for k in range(mm) if tuple(s) in Pset[k]]
        if not Ms:
            continue
        unused = set(Ms)
        a2 = {v: [] for v in verts}
        for k in Ms:
            a2[edges[k][0]].append(k)
            a2[edges[k][1]].append(k)
        while unused:
            k0 = min(unused)
            cyc = [k0]
            unused.discard(k0)
            u0, cur = edges[k0]
            while cur != u0:
                nxt = [k for k in a2[cur] if k in unused][0]
                cyc.append(nxt)
                unused.discard(nxt)
                a, b = edges[nxt]
                cur = b if a == cur else a
            blk = []
            for k in cyc:
                blk.extend(expansion[eids[k]])
            if blk:
                lifted.append(sorted(blk))
for exp in pre_faces:
    lifted.append(sorted(exp))

# ---- checks ----
checks = {"weights_multiset": weight_counter,
          "mass": str(mass), "mass_expected": str(QQ((P - 1)) / 12),
          "mass_ok": bool(mass == QQ(P - 1) / 12)}
c1_ok = True
maxdeg = []
for fc in lifted:
    deg = {}
    for k in fc:
        (u, v) = block_edges[k]
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    if not all(dv % 2 == 0 for dv in deg.values()):
        c1_ok = False
    a2 = defaultdict(set)
    for k in fc:
        (u, v) = block_edges[k]
        a2[u].add(v)
        a2[v].add(u)
    vs = list(deg.keys())
    s_, st = {vs[0]}, [vs[0]]
    while st:
        c = st.pop()
        for dd in a2[c]:
            if dd not in s_:
                s_.add(dd)
                st.append(dd)
    if s_ != set(vs):
        c1_ok = False
    maxdeg.append(int(max(deg.values())))
checks["C1_faces_closed_circuits"] = bool(c1_ok)
checks["face_max_degree"] = maxdeg
cover = [0] * m0
for fc in lifted:
    for k in fc:
        cover[k] += 1
checks["C2_double_cover"] = bool(all(c == 2 for c in cover))
checks["C3_euler"] = [int(V), int(m0), int(len(lifted)),
                      int(V - m0 + len(lifted))]
mod2 = [sum(1 for fc in lifted for k in fc if k == e) % 2
        for e in range(m0)]
checks["C4_mod2_zero"] = bool(all(z == 0 for z in mod2))

lit_edges = "![" + ", ".join("(%d, %d)" % (u, v) for (u, v) in block_edges) + "]"
lit_faces = ["[" + ", ".join(str(int(k)) for k in fc) + "]"
             for fc in sorted(lifted)]
lit_weights = "![" + ", ".join(str(int(x)) for x in weights) + "]"

out = {
    "p": int(P), "H": int(n),
    "checks": checks,
    "weights": [int(x) for x in weights],
    "block_verts": [int(v) for v in block_verts],
    "block_edges": [[int(u), int(v)] for (u, v) in block_edges],
    "faces": [[int(k) for k in fc] for fc in sorted(lifted)],
    "loops": {str(k): v for k, v in loops.items()},
    "n_bridges": int(len(brs)),
    "lean_literals": {"blockEdges": lit_edges, "faces": lit_faces,
                      "weights": lit_weights},
}
print(json.dumps(checks, indent=1))
print("V=%d E=%d F=%d chi=%d bridges=%d" % (V, m0, len(lifted),
                                            V - m0 + len(lifted), len(brs)))
with open(os.path.join(OUTDIR, "202b_cdc_certificate_feed_251.json"),
          "w") as fh:
    json.dump(out, fh, indent=1)
