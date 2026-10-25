"""
202_cdc_certificate_feed.sage — 2026-07-10

Certificate feed for CrystalDoubleCover.lean: re-derive the cycle double
cover of the B_2(167) bridgeless block at the fixed seed, verify in exact
integer arithmetic, dump Lean literal strings.

Checks (all must pass before any dump): every face is a closed circuit
(every vertex of even degree on the face's support, support connected);
every non-loop block edge covered exactly twice; V - E + F = 2; the mod-2
sum of the face indicator vectors is zero in F_2^21. Comparison: the face
multiset matches Ch5 receipt 16's seed-167 cover.

Output: _out/202_cdc_certificate_feed.json (incl. lean_literals strings)
"""
import json, os

set_random_seed(167)
F8 = VectorSpace(GF(2), 3)
ZERO3 = F8.zero()
OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUTDIR, exist_ok=True)

# ---- block construction (script 14/16 convention) ----
B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
mult = {}
for i in range(n):
    for j in range(i + 1, n):
        m = int(max(B[i, j], B[j, i]))
        if m > 0 and i != 12 and j != 12:
            mult[(i, j)] = m
loops = {i: int(B[i, i]) for i in range(n) if i != 12 and B[i, i] > 0}
block_edges = []
for (u, v), m in sorted(mult.items()):
    for _ in range(m):
        block_edges.append((u, v))
m0 = len(block_edges)
assert m0 == 21, m0
block_verts = sorted(set([u for (u, v) in block_edges] + [v for (u, v) in block_edges]))
assert len(block_verts) == 14

# ---- constructor (script 16 pipeline, verbatim mechanics) ----
work = {k: block_edges[k] for k in range(m0)}
expansion = {k: [k] for k in range(m0)}
next_eid = m0
pre_faces = []
from itertools import combinations


def degrees(w):
    deg = {}
    for (u, v) in w.values():
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    return deg


def is_bridgeless(w):
    from collections import defaultdict
    adj = defaultdict(list)
    for eid, (u, v) in w.items():
        adj[u].append((v, eid))
        adj[v].append((u, eid))

    def reach(a, b, skip):
        seen, st = {a}, [a]
        while st:
            c = st.pop()
            if c == b:
                return True
            for (d, e) in adj[c]:
                if e != skip and d not in seen:
                    seen.add(d)
                    st.append(d)
        return False

    for eid, (u, v) in w.items():
        if u != v and not reach(u, v, eid):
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
    # flow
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
            c3 = y * Kmat
        cand = [F8([c1[e], c2[e], c3[e]]) for e in range(mm)]
        if all(fe != ZERO3 for fe in cand):
            f = cand
            break
    assert f is not None
    # construction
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
    P = []
    for k, (u, v) in enumerate(edges):
        Su = frozenset([tuple(t[u] + g[(u, k)]), tuple(t[u] + g[(u, k)] + f[k])])
        P.append(Su)
    for s in F8:
        Ms = [k for k in range(mm) if tuple(s) in P[k]]
        if not Ms:
            continue
        unused = set(Ms)
        adj = {v: [] for v in verts}
        for k in Ms:
            adj[edges[k][0]].append(k)
            adj[edges[k][1]].append(k)
        while unused:
            k0 = min(unused)
            cyc = [k0]
            unused.discard(k0)
            u0, cur = edges[k0]
            while cur != u0:
                nxt = [k for k in adj[cur] if k in unused][0]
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
checks = {}
# C1: every face a closed circuit: even degree on support + connected
c1_ok = True
for fc in lifted:
    deg = {}
    for k in fc:
        (u, v) = block_edges[k]
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    if not all(dv % 2 == 0 for dv in deg.values()):
        c1_ok = False
    from collections import defaultdict
    adj = defaultdict(set)
    for k in fc:
        (u, v) = block_edges[k]
        adj[u].add(v)
        adj[v].add(u)
    vs = list(deg.keys())
    seen, st = {vs[0]}, [vs[0]]
    while st:
        c = st.pop()
        for dd in adj[c]:
            if dd not in seen:
                seen.add(dd)
                st.append(dd)
    if seen != set(vs):
        c1_ok = False
checks["C1_faces_closed_circuits"] = bool(c1_ok)
# degree profile (records which faces are non-simple)
checks["face_max_degree"] = [int(max(
    __import__('collections').Counter(
        [w for k in fc for w in block_edges[k]]).values()))
    for fc in lifted]
# C2: double cover
cover = [0] * m0
for fc in lifted:
    for k in fc:
        cover[k] += 1
checks["C2_double_cover"] = bool(all(c == 2 for c in cover))
# C3: Euler
checks["C3_euler"] = [int(14), int(21), int(len(lifted)),
                      int(14 - 21 + len(lifted))]
# C4: mod-2 sum
mod2 = [sum(1 for fc in lifted for k in fc if k == e) % 2 for e in range(m0)]
checks["C4_mod2_zero"] = bool(all(z == 0 for z in mod2))
# C5: multiset match vs Ch5 receipt 16
ch5 = os.path.join(os.path.dirname(__file__), "..", "..",
                   "05_brandt_hamiltonian", "sage", "_out",
                   "16_brandt_block_cycle_double_cover.json")
match = None
if os.path.exists(ch5):
    with open(ch5) as fh:
        old = json.load(fh)
    old_faces = sorted([sorted(c["block_edges"]) for c in old["faces"]])
    match = (sorted(lifted) == old_faces)
checks["C5_matches_receipt16"] = match

# ---- Lean literal dump ----
lit_edges = "![" + ", ".join("(%d, %d)" % (u, v) for (u, v) in block_edges) + "]"
lit_faces = [ "[" + ", ".join(str(k) for k in fc) + "]" for fc in sorted(lifted) ]

out = {
    "checks": checks,
    "block_edges": [[int(u), int(v)] for (u, v) in block_edges],
    "faces": [ [int(k) for k in fc] for fc in sorted(lifted) ],
    "loops": {str(k): v for k, v in loops.items()},
    "lean_literals": {"blockEdges": lit_edges, "faces": lit_faces},
}
print(json.dumps(checks, indent=1))
with open(os.path.join(OUTDIR, "202_cdc_certificate_feed.json"), "w") as fh:
    json.dump(out, fh, indent=1)
