"""
16_brandt_block_cycle_double_cover.sage — 2026-07-10

Explicit cycle double cover of the bridgeless block of B_2(167)
(the 14-vertex multigraph after removing pendant vertex 12 and the
bridge (9,12); convention as in script 14: undirected edge (i,j) with
multiplicity max(B[i,j], B[j,i]), diagonal = loops).

Pipeline: loops -> 1-cycles taken twice, removed; degree-2 vertices
suppressed (loop-aware: a suppression collapsing a parallel pair to a
loop emits that cycle taken twice); degree>=4 vertices split into
degree-3 pairs joined by a virtual edge (first bridgeless-preserving
pairing); the loopless cubic reduction gets the cdc_proof.pdf
construction (nowhere-zero F_2^3-flow -> gluing system -> P_e ->
families M_s); faces lifted back through splits and suppressions.

Verified: every block edge (incl. loops) covered exactly twice.
Reported: faces, lengths, families s in F_2^3, Euler characteristic
V - E + F under stated edge conventions. Raw cycles saved to JSON.

Output: _out/16_brandt_block_cycle_double_cover.{txt,json}
"""
import json, os

set_random_seed(167)
F8 = VectorSpace(GF(2), 3)
ZERO3 = F8.zero()

# ---------------- block construction (script 14 convention) ---------------
B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
block_edges = []          # (u, v) with multiplicity, u < v, no vertex 12
for i in range(n):
    for j in range(i + 1, n):
        if i == 12 or j == 12:
            continue
        for _ in range(int(max(B[i, j], B[j, i]))):
            block_edges.append((i, j))
block_loops = {i: int(B[i, i]) for i in range(n) if i != 12 and B[i, i] > 0}
m0 = len(block_edges)

# ---------------- reduction with lift bookkeeping --------------------------
# working edge list: dict eid -> (u, v); expansion eid -> [block edge ids]
work = {k: block_edges[k] for k in range(m0)}
expansion = {k: [k] for k in range(m0)}
next_eid = m0
pre_faces = []            # faces emitted during reduction, as block-edge id lists
log = []

# loops of the block: 1-cycles taken twice (block loop edges tracked separately)
loop_faces = []
for v, w in sorted(block_loops.items()):
    for _ in range(w):
        loop_faces.append(("loop", v))
        loop_faces.append(("loop", v))
        log.append("loop at %d: 1-cycle taken twice" % v)


def degrees(work):
    deg = {}
    for (u, v) in work.values():
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    return deg


def is_bridgeless(work):
    """No single working edge disconnects its component (multigraph)."""
    from collections import defaultdict
    ids = list(work.keys())
    adj = defaultdict(list)
    for eid, (u, v) in work.items():
        adj[u].append((v, eid))
        adj[v].append((u, eid))

    def reachable(a, b, skip):
        seen, stack = {a}, [a]
        while stack:
            x = stack.pop()
            if x == b:
                return True
            for (y, eid) in adj[x]:
                if eid != skip and y not in seen:
                    seen.add(y)
                    stack.append(y)
        return False

    for eid, (u, v) in work.items():
        if u != v and not reachable(u, v, eid):
            return False
    return True


changed = True
splits = []               # virtual eids
while changed:
    changed = False
    deg = degrees(work)
    # drop isolated vertices implicitly (only edges are tracked)
    # suppress a degree-2 vertex
    v2 = [v for v, d in deg.items() if d == 2]
    if v2:
        v = v2[0]
        inc = [eid for eid, (a, b) in work.items() if v in (a, b)]
        e1, e2 = inc
        a = work[e1][0] if work[e1][1] == v else work[e1][1]
        b = work[e2][0] if work[e2][1] == v else work[e2][1]
        exp = expansion[e1] + expansion[e2]
        for eid in inc:
            del work[eid], expansion[eid]
        if a == b:
            # collapsed to a loop at a: this closed cycle is taken twice
            pre_faces.append(list(exp))
            pre_faces.append(list(exp))
            log.append("suppress %d: parallel pair -> cycle %s taken twice" % (v, exp))
        else:
            work[next_eid] = (min(a, b), max(a, b))
            expansion[next_eid] = exp
            log.append("suppress %d: edges %d+%d -> edge %d=(%d,%d)" % (v, e1, e2, next_eid, a, b))
            next_eid += 1
        changed = True
        continue
    # split a degree>=4 vertex
    v4 = [v for v, d in deg.items() if d >= 4]
    if v4:
        v = v4[0]
        inc = [eid for eid, (a, b) in work.items() if v in (a, b)]
        from itertools import combinations
        done = False
        for pair in combinations(inc, 2):
            trial = {k: tuple(x) for k, x in work.items()}
            newv = ("s%d" % next_eid)      # fresh split vertex label
            for eid in pair:
                (a, b) = trial[eid]
                trial[eid] = (newv, a if b == v else b)
            trial[next_eid] = (v, newv)
            if is_bridgeless(trial):
                for eid in pair:
                    (a, b) = work[eid]
                    other = a if b == v else b
                    work[eid] = (newv, other)
                work[next_eid] = (v, newv)
                expansion[next_eid] = []   # virtual edge: contracts on lift
                splits.append(next_eid)
                log.append("split %s: edges %s -> new vertex %s, virtual edge %d"
                           % (v, list(pair), newv, next_eid))
                next_eid += 1
                done = True
                break
        assert done, "no bridgeless-preserving split at %s" % v
        changed = True
        continue

deg = degrees(work)
verts = sorted(deg.keys(), key=str)
assert all(d == 3 for d in deg.values()), "reduction not cubic: %s" % deg
assert is_bridgeless(work), "reduction not bridgeless"
eids = sorted(work.keys())
edges = [work[k] for k in eids]

# ---------------- the cdc_proof.pdf construction ---------------------------
def incidence_gf2(edges, verts):
    vidx = {v: i for i, v in enumerate(verts)}
    A = matrix(GF(2), len(verts), len(edges))
    for k, (u, v) in enumerate(edges):
        A[vidx[u], k] += 1
        A[vidx[v], k] += 1
    return A, vidx


def find_nz_flow(edges, verts, max_tries=4000):
    A, _ = incidence_gf2(edges, verts)
    Kmat = A.right_kernel().basis_matrix()
    k, m = Kmat.nrows(), Kmat.ncols()
    for tries in range(1, max_tries + 1):
        c1 = random_vector(GF(2), k) * Kmat
        c2 = random_vector(GF(2), k) * Kmat
        R = [e for e in range(m) if c1[e] == 0 and c2[e] == 0]
        if not R:
            c3 = vector(GF(2), m)
        else:
            KR = Kmat.matrix_from_columns(R).transpose()
            try:
                y = KR.solve_right(vector(GF(2), [1] * len(R)))
            except ValueError:
                continue
            c3 = y * Kmat
        f = [F8([c1[e], c2[e], c3[e]]) for e in range(m)]
        if all(fe != ZERO3 for fe in f):
            return f, tries
    return None, max_tries


def cdc_construct(edges, verts, f):
    vidx = {v: i for i, v in enumerate(verts)}
    n, m = len(verts), len(edges)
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
    d = [g[(edges[k][0], k)] + g[(edges[k][1], k)] for k in range(m)]
    nvar = 3 * n + m
    Mrows, rhs = [], []
    for k, (u, v) in enumerate(edges):
        for bit in range(3):
            row = [GF(2)(0)] * nvar
            row[3 * vidx[u] + bit] += 1
            row[3 * vidx[v] + bit] += 1
            row[3 * n + k] = f[k][bit]
            Mrows.append(row)
            rhs.append(d[k][bit])
    sol = matrix(GF(2), Mrows).solve_right(vector(GF(2), rhs))
    t = {v: F8([sol[3 * vidx[v] + b] for b in range(3)]) for v in verts}
    P = []
    for k, (u, v) in enumerate(edges):
        Su = frozenset([tuple(t[u] + g[(u, k)]), tuple(t[u] + g[(u, k)] + f[k])])
        Sv = frozenset([tuple(t[v] + g[(v, k)]), tuple(t[v] + g[(v, k)] + f[k])])
        assert Su == Sv and len(Su) == 2
        P.append(Su)
    cycles = []
    for s in F8:
        Ms = [k for k in range(m) if tuple(s) in P[k]]
        if not Ms:
            continue
        deg = {v: 0 for v in verts}
        for k in Ms:
            deg[edges[k][0]] += 1
            deg[edges[k][1]] += 1
        assert all(dv in (0, 2) for dv in deg.values())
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
            cycles.append({"s": tuple(s), "edges": cyc})
    return cycles


f, tries = find_nz_flow(edges, verts)
assert f is not None
cycles = cdc_construct(edges, verts, f)

# ---------------- lift back to the block -----------------------------------
lifted = []
for c in cycles:
    blk = []
    for k in c["edges"]:
        blk.extend(expansion[eids[k]])
    lifted.append({"s": [int(x) for x in c["s"]], "block_edges": blk,
                   "len": len(blk)})
for exp in pre_faces:
    lifted.append({"s": None, "block_edges": list(exp), "len": len(exp)})

# coverage check on non-loop block edges
cover = [0] * m0
for c in lifted:
    for k in c["block_edges"]:
        cover[k] += 1
double_cover = all(cv == 2 for cv in cover)
loop_cover_ok = (len(loop_faces) == 2 * sum(block_loops.values()))

# drop zero-length lifts (a face made only of virtual edges), if any
lifted = [c for c in lifted if c["len"] > 0]

# ---------------- report ---------------------------------------------------
V_blk = 14
E_nonloop = m0
E_withloops = m0 + sum(block_loops.values())
F_faces = len(lifted)
F_withloops = F_faces + len(loop_faces)

fam_sizes = {}
for c in lifted:
    key = str(tuple(c["s"])) if c["s"] is not None else "reduction"
    fam_sizes.setdefault(key, []).append(c["len"])

lines = []
lines.append("B_2(167) bridgeless block: cycle double cover (cdc_proof.pdf construction)")
lines.append("block: V=%d  E(non-loop, mult)=%d  loops=%s" % (V_blk, E_nonloop, block_loops))
lines.append("reduction: %s" % "; ".join(log))
lines.append("cubic reduction: V=%d E=%d, flow tries=%d" % (len(verts), len(edges), tries))
lines.append("double cover on non-loop edges: %s" % double_cover)
lines.append("loop edges covered twice each: %s" % loop_cover_ok)
lines.append("faces (non-loop): %d, lengths %s" % (F_faces, sorted(c["len"] for c in lifted)))
lines.append("loop faces (1-cycles): %d" % len(loop_faces))
lines.append("families {s or 'reduction': lengths}:")
for k in sorted(fam_sizes):
    lines.append("  %s : %s" % (k, sorted(fam_sizes[k])))
lines.append("Euler characteristic V - E + F:")
lines.append("  non-loop convention : %d - %d + %d = %d"
             % (V_blk, E_nonloop, F_faces, V_blk - E_nonloop + F_faces))
lines.append("  with loops          : %d - %d + %d = %d"
             % (V_blk, E_withloops, F_withloops, V_blk - E_withloops + F_withloops))

out = "\n".join(lines)
print(out)

outdir = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "16_brandt_block_cycle_double_cover")
with open(base + ".txt", "w") as fh:
    fh.write(out + "\n")
with open(base + ".json", "w") as fh:
    json.dump({
        "convention": "max(B[i,j],B[j,i]) multigraph, vertex 12 and bridge removed",
        "block_edges": [[int(u), int(v)] for (u, v) in block_edges],
        "block_loops": {str(k): v for k, v in block_loops.items()},
        "reduction_log": log,
        "flow_tries": int(tries),
        "double_cover_nonloop": bool(double_cover),
        "loop_cover_ok": bool(loop_cover_ok),
        "faces": lifted,
        "loop_faces": [list(map(str, lf)) for lf in loop_faces],
        "euler_nonloop": int(V_blk - E_nonloop + F_faces),
        "euler_withloops": int(V_blk - E_withloops + F_withloops),
    }, fh, indent=2)
